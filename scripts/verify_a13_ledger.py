"""Independent audit & spot re-verification script for the A13 certified DRAT ledger.

Checks ``results/a13_certified_ledger.jsonl`` for:
1. Complete, gap-free coverage of all 3,326 star-orbit cubes:
     - k0_N  : 0 .. 772   (773 cubes)
     - k1_Hw : 0 .. 1399  (1,400 cubes)
     - k1_Nw : 0 .. 1152  (1,153 cubes)
2. Every cube has status == 'VERIFIED_UNSAT', verified == True, valid SHA-256 digests,
   and a 's VERIFIED (...)' checker message.
3. Optional ``--spot-check N`` mode that deterministically picks N cubes from the ledger,
   rebuilds their exact DIMACS CNF from scratch, confirms cnf_sha256 matches the ledger
   bit-for-bit, re-solves with cadical195, and re-verifies the DRAT proof with drat_checker.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from wild_numbers.a13 import build_a13_base, build_cube_clauses, get_cube_family  # noqa: E402

EXPECTED_COUNTS: dict[str, int] = {
    "k0_N": 773,
    "k1_Hw": 1400,
    "k1_Nw": 1153,
}


def audit_ledger(ledger_path: Path) -> tuple[dict[tuple[str, int], dict[str, object]], bool]:
    if not ledger_path.exists():
        raise FileNotFoundError(f"Ledger not found: {ledger_path}")

    verified: dict[tuple[str, int], dict[str, object]] = {}
    bad_records = 0
    total_lines = 0
    total_proof_steps = 0
    total_solve_sec = 0.0
    total_check_sec = 0.0

    for line_no, raw in enumerate(ledger_path.read_text(encoding="utf-8").splitlines(), 1):
        if not raw.strip():
            continue
        total_lines += 1
        rec = json.loads(raw)
        fam = rec.get("family")
        idx = rec.get("cube_index")
        if fam not in EXPECTED_COUNTS or not isinstance(idx, int):
            bad_records += 1
            print(f"ERROR line {line_no}: unknown family/index ({fam}, {idx})")
            continue
        if not (0 <= idx < EXPECTED_COUNTS[fam]):
            bad_records += 1
            print(f"ERROR line {line_no}: out-of-range cube index {fam}[{idx}]")
            continue
        ok = (
            rec.get("status") == "VERIFIED_UNSAT"
            and rec.get("verified") is True
            and isinstance(rec.get("cnf_sha256"), str)
            and len(rec["cnf_sha256"]) == 64
            and isinstance(rec.get("proof_sha256"), str)
            and len(rec["proof_sha256"]) == 64
            and str(rec.get("checker_msg", "")).startswith("s VERIFIED")
        )
        if not ok:
            bad_records += 1
            print(f"ERROR line {line_no}: unverified record {fam}[{idx}]: {rec.get('status')}")
            continue
        key = (fam, idx)
        if key not in verified:
            verified[key] = rec
            total_proof_steps += int(rec.get("proof_lines", 0))
            total_solve_sec += float(rec.get("solve_sec", 0.0))
            total_check_sec += float(rec.get("check_sec", 0.0))

    all_complete = bad_records == 0
    print(f"Ledger file: {ledger_path} ({total_lines} lines, {len(verified)} unique certified cubes)")
    for fam, expected in EXPECTED_COUNTS.items():
        present = [i for i in range(expected) if (fam, i) in verified]
        missing = [i for i in range(expected) if (fam, i) not in verified]
        if missing:
            all_complete = False
        print(
            f"  {fam:5s}: {len(present):4d} / {expected:4d} certified"
            + (f" (missing {len(missing)}, first 5: {missing[:5]})" if missing else " [COMPLETE]")
        )
    print(
        f"  Totals: proof_steps={total_proof_steps:,}, "
        f"solve_core_hours={total_solve_sec/3600.0:.2f}h, "
        f"drat_check_core_hours={total_check_sec/3600.0:.2f}h, "
        f"bad_records={bad_records}"
    )
    return verified, all_complete


def _ensure_drat_checker() -> Path:
    """Compile scripts/drat_checker.c if not already cached."""
    c_src = ROOT / "scripts" / "drat_checker.c"
    bin_dir = ROOT / ".cache" / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    exe_name = "drat_checker.exe" if os.name == "nt" else "drat_checker"
    exe = bin_dir / exe_name
    if not exe.exists() or exe.stat().st_mtime < c_src.stat().st_mtime:
        cc = os.environ.get("CC", "gcc")
        res = subprocess.run(
            [cc, "-O3", "-std=c11", str(c_src), "-o", str(exe)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"Failed to compile {c_src} with {cc}:\n{res.stderr}")
    return exe


def spot_reverify(
    verified: dict[tuple[str, int], dict[str, object]],
    count: int,
    seed: int,
) -> None:
    if count <= 0 or not verified:
        return
    exe = _ensure_drat_checker()

    rng = random.Random(seed)
    keys = sorted(verified.keys())
    sample = rng.sample(keys, min(count, len(keys)))
    bases = {}
    specs = {}
    print(f"\nRunning independent spot re-verification on {len(sample)} cubes (seed={seed})...")
    for fam, idx in sample:
        rec = verified[(fam, idx)]
        if fam not in specs:
            specs[fam] = get_cube_family(fam)
            k = specs[fam].k
            if k not in bases:
                bases[k] = build_a13_base(k, exact_bad=True, use_bad_cardinality=True)
        base = bases[specs[fam].k]
        extra, total_nv, _ = build_cube_clauses(base, specs[fam], idx, max_autos=60)
        all_cl = base.clauses + extra
        cnf_bytes = (
            f"p cnf {total_nv} {len(all_cl)}\n"
            + "".join(" ".join(map(str, c)) + " 0\n" for c in all_cl)
        ).encode("ascii")
        cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()
        if cnf_sha != rec["cnf_sha256"]:
            raise AssertionError(f"CNF SHA-256 mismatch on {fam}[{idx}]")

        t0 = time.perf_counter()
        with Solver(name="cadical195", bootstrap_with=all_cl, with_proof=True) as s:
            if s.solve():
                raise AssertionError(f"Spot check found SAT on {fam}[{idx}]")
            proof_bytes = ("\n".join(s.get_proof()) + "\n").encode("ascii")

        with tempfile.NamedTemporaryFile("wb", suffix=".cnf", delete=False) as tf:
            tf.write(cnf_bytes)
            tmp_cnf = tf.name
        try:
            proc = subprocess.run([str(exe), tmp_cnf, "-"], input=proof_bytes, capture_output=True)
        finally:
            Path(tmp_cnf).unlink(missing_ok=True)
        out = proc.stdout.decode("utf-8", errors="replace").strip()
        if proc.returncode != 0 or not out.startswith("s VERIFIED"):
            raise AssertionError(f"Spot DRAT check failed on {fam}[{idx}]: {proc.stderr.decode()}")
        print(f"  OK {fam}[{idx}]: cnf_sha256 matched, re-solved & DRAT re-verified in {time.perf_counter()-t0:.2f}s")


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit A13 certified DRAT ledger.")
    parser.add_argument(
        "--ledger",
        type=Path,
        default=ROOT / "results" / "a13_certified_ledger.jsonl",
    )
    parser.add_argument("--spot-check", type=int, default=0, help="Number of random cubes to re-solve & re-check.")
    parser.add_argument("--seed", type=int, default=20261205)
    parser.add_argument("--require-complete", action="store_true", help="Exit nonzero if any of the 3,326 cubes is missing.")
    args = parser.parse_args()

    verified, complete = audit_ledger(args.ledger)
    if args.spot_check > 0:
        spot_reverify(verified, args.spot_check, args.seed)
    if args.require_complete and not complete:
        sys.exit(1)
    if args.spot_check > 0:
        # Avoid PySAT/CaDiCaL teardown crash on Windows after proof extraction.
        sys.stdout.flush()
        os._exit(0)


if __name__ == "__main__":
    main()
