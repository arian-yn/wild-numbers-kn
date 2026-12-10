"""Parallel DRAT-certified SAT cube-and-conquer runner and benchmark for A13 (K_13 / K_14).

Solves isomorph-free star cubes of A13(0) and A13(1) using PySAT's ``cadical195`` with
in-memory DRAT proof logging and verifies every UNSAT proof immediately via the standalone
compiled C11 checker ``scripts/drat_checker.c`` (streamed over stdin, zero proof disk bloat).

Modes:
  1. Stratified benchmark across all 3 cube families ('k0_N', 'k1_Hw', 'k1_Nw'):
       python -u scripts/run_a13_drat_cubes.py --benchmark --samples-per-family 16 --workers 12
  2. Resumable slice / full certified run:
       python -u scripts/run_a13_drat_cubes.py --family all --workers 12
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from wild_numbers.a13 import (  # noqa: E402
    A13BaseEncoding,
    CubeFamilySpec,
    build_a13_base,
    build_cube_clauses,
    get_cube_family,
)

FAMILIES: tuple[str, ...] = ("k0_N", "k1_Hw", "k1_Nw")


def ensure_compiled_drat_checker() -> Path:
    """Compile scripts/drat_checker.c with gcc -O3 if missing or out of date."""
    c_src = ROOT / "scripts" / "drat_checker.c"
    bin_dir = ROOT / ".cache" / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    exe_name = "drat_checker.exe" if os.name == "nt" else "drat_checker"
    exe_path = bin_dir / exe_name

    if not exe_path.exists() or exe_path.stat().st_mtime < c_src.stat().st_mtime:
        cc = os.environ.get("CC", "gcc")
        cmd = [cc, "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", str(c_src), "-o", str(exe_path)]
        res = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"Failed to compile drat_checker.c with {cc}:\n{res.stderr}")
    return exe_path


def solve_and_certify_cube(
    family: str,
    cube_idx: int,
    bases: dict[int, A13BaseEncoding],
    specs: dict[str, CubeFamilySpec],
    checker_exe: str,
    solver_name: str,
) -> dict[str, object]:
    """Solve one (family, cube_index) and verify its DRAT proof with drat_checker."""
    t_start = time.perf_counter()
    if family not in specs:
        spec = get_cube_family(family)
        specs[family] = spec
        if spec.k not in bases:
            bases[spec.k] = build_a13_base(spec.k, exact_bad=True, use_bad_cardinality=True)
    spec = specs[family]
    base = bases[spec.k]

    extra_cl, total_nv, stab_order = build_cube_clauses(base, spec, cube_idx, max_autos=60)
    all_clauses = base.clauses + extra_cl

    cnf_lines = [f"p cnf {total_nv} {len(all_clauses)}\n"]
    cnf_lines.extend(" ".join(map(str, c)) + " 0\n" for c in all_clauses)
    cnf_bytes = "".join(cnf_lines).encode("ascii")
    cnf_sha256 = hashlib.sha256(cnf_bytes).hexdigest()

    t_solve0 = time.perf_counter()
    with Solver(name=solver_name, bootstrap_with=all_clauses, with_proof=True) as s:
        is_sat = s.solve()
        t_solve1 = time.perf_counter()
        proof_lines = s.get_proof() if not is_sat else []
    t_extract1 = time.perf_counter()

    solve_sec = t_solve1 - t_solve0
    extract_sec = t_extract1 - t_solve1

    if is_sat:
        return {
            "family": family,
            "cube_index": cube_idx,
            "status": "SATISFIABLE",
            "verified": False,
            "stab_order": stab_order,
            "num_vars": total_nv,
            "num_clauses": len(all_clauses),
            "cnf_sha256": cnf_sha256,
            "solve_sec": round(solve_sec, 4),
            "total_sec": round(time.perf_counter() - t_start, 4),
        }

    proof_line_count = len(proof_lines)
    proof_bytes = ("\n".join(proof_lines) + "\n").encode("ascii")
    del proof_lines
    proof_sha256 = hashlib.sha256(proof_bytes).hexdigest()

    with tempfile.NamedTemporaryFile("wb", suffix=".cnf", delete=False) as tf:
        tf.write(cnf_bytes)
        tmp_cnf = tf.name

    try:
        t_chk0 = time.perf_counter()
        proc = subprocess.run(
            [checker_exe, tmp_cnf, "-"],
            input=proof_bytes,
            capture_output=True,
        )
        check_sec = time.perf_counter() - t_chk0
    finally:
        Path(tmp_cnf).unlink(missing_ok=True)

    stdout_str = proc.stdout.decode("utf-8", errors="replace").strip()
    stderr_str = proc.stderr.decode("utf-8", errors="replace").strip()
    verified = proc.returncode == 0 and stdout_str.startswith("s VERIFIED")

    return {
        "family": family,
        "cube_index": cube_idx,
        "status": "VERIFIED_UNSAT" if verified else "PROOF_REJECTED",
        "verified": verified,
        "stab_order": stab_order,
        "num_vars": total_nv,
        "num_clauses": len(all_clauses),
        "proof_lines": proof_line_count,
        "cnf_sha256": cnf_sha256,
        "proof_sha256": proof_sha256,
        "checker_msg": stdout_str if verified else stderr_str,
        "solve_sec": round(solve_sec, 4),
        "extract_sec": round(extract_sec, 4),
        "check_sec": round(check_sec, 4),
        "total_sec": round(time.perf_counter() - t_start, 4),
    }


def worker_loop_main(checker_exe: str, solver_name: str) -> None:
    """Persistent subprocess worker reading 'family idx' lines on stdin and writing JSON lines."""
    bases: dict[int, A13BaseEncoding] = {}
    specs: dict[str, CubeFamilySpec] = {}
    for raw in sys.stdin:
        line = raw.strip()
        if not line:
            continue
        if line == "QUIT":
            break
        fam, idx_s = line.split()
        rec = solve_and_certify_cube(fam, int(idx_s), bases, specs, checker_exe, solver_name)
        sys.stdout.write("RESULT " + json.dumps(rec) + "\n")
        sys.stdout.flush()
    os._exit(0)


def stratified_indices(total: int, count: int) -> list[int]:
    if count >= total:
        return list(range(total))
    if count <= 1:
        return [0]
    return sorted({round(i * (total - 1) / (count - 1)) for i in range(count)})


def load_verified_set(ledger_path: Path) -> set[tuple[str, int]]:
    done: set[tuple[str, int]] = set()
    if ledger_path.exists():
        for line in ledger_path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            rec = json.loads(line)
            if rec.get("status") == "VERIFIED_UNSAT" and rec.get("verified") is True:
                done.add((rec["family"], int(rec["cube_index"])))
    return done


def run_tasks_parallel(
    tasks: list[tuple[str, int]],
    workers: int,
    solver_name: str,
    ledger_path: Path | None,
) -> tuple[list[dict[str, object]], float]:
    exe_path = ensure_compiled_drat_checker()
    if not tasks:
        return [], 0.0
    if ledger_path is not None:
        ledger_path.parent.mkdir(parents=True, exist_ok=True)

    task_iter = iter(tasks)
    lock = threading.Lock()
    results: list[dict[str, object]] = []
    errors: list[str] = []
    done_count = 0
    total_tasks = len(tasks)
    t_wall0 = time.perf_counter()

    ledger_fh = open(ledger_path, "a", encoding="utf-8") if ledger_path else None

    def next_task() -> tuple[str, int] | None:
        with lock:
            if errors:
                return None
            return next(task_iter, None)

    def driver_thread() -> None:
        nonlocal done_count
        proc = subprocess.Popen(
            [
                sys.executable,
                "-u",
                str(Path(__file__).resolve()),
                "--worker-loop",
                "--checker-exe",
                str(exe_path),
                "--solver",
                solver_name,
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert proc.stdin is not None and proc.stdout is not None and proc.stderr is not None
        try:
            while True:
                item = next_task()
                if item is None:
                    proc.stdin.write("QUIT\n")
                    proc.stdin.flush()
                    break
                fam, idx = item
                proc.stdin.write(f"{fam} {idx}\n")
                proc.stdin.flush()

                resp = ""
                while True:
                    out_line = proc.stdout.readline()
                    if not out_line:
                        err_txt = proc.stderr.read()
                        with lock:
                            errors.append(
                                f"Worker exited unexpectedly on {fam}[{idx}] (rc={proc.poll()}): {err_txt}"
                            )
                        return
                    if out_line.startswith("RESULT "):
                        resp = out_line[len("RESULT ") :].strip()
                        break

                rec = json.loads(resp)
                with lock:
                    results.append(rec)
                    done_count += 1
                    cur_n = done_count
                    if ledger_fh is not None:
                        ledger_fh.write(json.dumps(rec) + "\n")
                        ledger_fh.flush()
                    log_every = 25 if total_tasks > 100 else 1
                    if not rec["verified"] or cur_n <= 5 or cur_n % log_every == 0 or cur_n == total_tasks:
                        elapsed = max(0.001, time.perf_counter() - t_wall0)
                        rate = cur_n / elapsed
                        eta_min = ((total_tasks - cur_n) / rate) / 60.0 if rate > 0 else 0.0
                        print(
                            f"[{cur_n}/{total_tasks} | {elapsed/60.0:.1f}m elapsed, ETA {eta_min:.1f}m] "
                            f"{rec['family']}[{rec['cube_index']}] -> {rec['status']} "
                            f"(solve={rec.get('solve_sec')}s, check={rec.get('check_sec', 0.0)}s, "
                            f"proof_lines={rec.get('proof_lines', 0):,})",
                            flush=True,
                        )
                    if not rec["verified"]:
                        errors.append(f"Cube failed certification: {rec}")
                        return
        finally:
            if proc.poll() is None:
                proc.kill()
            proc.wait()

    n_threads = min(workers, len(tasks))
    threads = [threading.Thread(target=driver_thread, daemon=True) for _ in range(n_threads)]
    try:
        for t in threads:
            t.start()
        for t in threads:
            t.join()
    finally:
        if ledger_fh is not None:
            ledger_fh.close()

    if errors:
        raise RuntimeError(errors[0])

    wall_sec = time.perf_counter() - t_wall0
    return results, wall_sec


def main() -> None:
    parser = argparse.ArgumentParser(description="Parallel DRAT-certified A13 cube solver.")
    parser.add_argument("--worker-loop", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--checker-exe", type=str, default="", help=argparse.SUPPRESS)
    parser.add_argument("--benchmark", action="store_true", help="Run stratified benchmark across all 3 families.")
    parser.add_argument("--samples-per-family", type=int, default=16, help="Cubes per family in benchmark mode.")
    parser.add_argument("--family", choices=[*FAMILIES, "all"], default="all")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--end", type=int, default=10**9)
    parser.add_argument("--workers", type=int, default=min(12, max(1, (os.cpu_count() or 4) // 2)))
    parser.add_argument("--solver", type=str, default="cadical195")
    parser.add_argument(
        "--ledger",
        type=Path,
        default=ROOT / "results" / "a13_certified_ledger.jsonl",
    )
    parser.add_argument(
        "--summary-out",
        type=Path,
        default=ROOT / "results" / "a13_run_summary.json",
    )
    args = parser.parse_args()

    if args.worker_loop:
        worker_loop_main(args.checker_exe, args.solver)
        return

    specs = {fam: get_cube_family(fam) for fam in FAMILIES}
    done = load_verified_set(args.ledger)

    # Interleave families in benchmark mode so workers sample all 3 families evenly
    tasks: list[tuple[str, int]] = []
    if args.benchmark:
        per_fam = {
            fam: stratified_indices(len(specs[fam].orbits), args.samples_per_family)
            for fam in FAMILIES
        }
        max_len = max(len(v) for v in per_fam.values())
        for pos in range(max_len):
            for fam in FAMILIES:
                if pos < len(per_fam[fam]):
                    idx = per_fam[fam][pos]
                    if (fam, idx) not in done:
                        tasks.append((fam, idx))
    else:
        target_fams = FAMILIES if args.family == "all" else (args.family,)
        for fam in target_fams:
            hi = min(args.end, len(specs[fam].orbits))
            for i in range(max(0, args.start), hi):
                if (fam, i) not in done:
                    tasks.append((fam, i))

    print(
        f"Starting certified A13 run: {len(tasks)} pending tasks "
        f"(already certified in ledger: {len(done)}), workers={args.workers}, solver={args.solver}",
        flush=True,
    )
    new_results, wall_sec = run_tasks_parallel(tasks, args.workers, args.solver, args.ledger)

    all_records: list[dict[str, object]] = []
    if args.ledger.exists():
        for line in args.ledger.read_text(encoding="utf-8").splitlines():
            if line.strip():
                all_records.append(json.loads(line))
    else:
        all_records = new_results

    by_fam: dict[str, dict[int, dict[str, object]]] = {fam: {} for fam in FAMILIES}
    for r in all_records:
        if r.get("verified") and r["family"] in by_fam:
            by_fam[str(r["family"])][int(r["cube_index"])] = r

    fam_summary: dict[str, object] = {}
    total_certified = 0
    total_proof_steps = 0
    total_solve_sec = 0.0
    total_extract_sec = 0.0
    total_check_sec = 0.0
    total_core_sec = 0.0
    est_total_core_sec = 0.0
    for fam in FAMILIES:
        recs = list(by_fam[fam].values())
        total_cubes = len(specs[fam].orbits)
        total_certified += len(recs)
        if recs:
            fam_steps = sum(int(r.get("proof_lines", 0)) for r in recs)
            fam_solve = sum(float(r["solve_sec"]) for r in recs)
            fam_extract = sum(float(r.get("extract_sec", 0.0)) for r in recs)
            fam_check = sum(float(r["check_sec"]) for r in recs)
            fam_core = sum(float(r["total_sec"]) for r in recs)
            mean_total = fam_core / len(recs)
            mean_solve = fam_solve / len(recs)
            mean_check = fam_check / len(recs)
            max_total = max(float(r["total_sec"]) for r in recs)
            total_proof_steps += fam_steps
            total_solve_sec += fam_solve
            total_extract_sec += fam_extract
            total_check_sec += fam_check
            total_core_sec += fam_core
            est_total_core_sec += mean_total * total_cubes
        else:
            fam_steps = 0
            fam_solve = fam_check = fam_core = 0.0
            mean_total = mean_solve = mean_check = max_total = 0.0
        fam_summary[fam] = {
            "total_cubes": total_cubes,
            "certified_cubes": len(recs),
            "proof_steps": fam_steps,
            "mean_solve_sec": round(mean_solve, 3),
            "mean_drat_check_sec": round(mean_check, 3),
            "mean_total_core_sec": round(mean_total, 3),
            "max_total_core_sec": round(max_total, 3),
            "solve_core_hours": round(fam_solve / 3600.0, 3),
            "drat_check_core_hours": round(fam_check / 3600.0, 3),
            "total_core_hours": round(fam_core / 3600.0, 3),
        }

    batch_core_sec = sum(float(r["total_sec"]) for r in new_results)
    eff_speedup = (batch_core_sec / wall_sec) if wall_sec > 0 and new_results else float(args.workers)
    est_full_wall_min = (est_total_core_sec / eff_speedup) / 60.0 if eff_speedup > 0 else 0.0

    summary = {
        "solver": args.solver,
        "workers_used": args.workers,
        "cpu_count": os.cpu_count(),
        "total_a13_cubes": sum(len(specs[f].orbits) for f in FAMILIES),
        "certified_cubes": total_certified,
        "total_proof_steps": total_proof_steps,
        "total_rat_steps": 0,
        "solve_core_hours": round(total_solve_sec / 3600.0, 2),
        "extract_core_hours": round(total_extract_sec / 3600.0, 2),
        "drat_check_core_hours": round(total_check_sec / 3600.0, 2),
        "total_core_hours": round(total_core_sec / 3600.0, 2),
        "last_batch_cubes_run": len(new_results),
        "last_batch_wall_sec": round(wall_sec, 2),
        "last_batch_core_sec": round(batch_core_sec, 2),
        "empirical_parallel_speedup": round(eff_speedup, 2),
        "estimated_full_wall_minutes_at_observed_speedup": round(est_full_wall_min, 1),
        "families": fam_summary,
    }
    args.summary_out.parent.mkdir(parents=True, exist_ok=True)
    args.summary_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("\nA13 DRAT run summary:")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
