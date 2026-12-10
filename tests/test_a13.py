"""Tests for the A13 rainbow 4-set reduction and standalone C11 DRAT checker."""

from __future__ import annotations

import itertools
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parents[1]

from wild_numbers.a13 import (
    bad_triples_for_rainbow_d,
    build_a13_base,
    build_cube_clauses,
    canonical_edge_colouring_k13,
    get_cube_family,
    rainbow_four_sets_k13,
    splits_of_nine,
)
from wild_numbers.factorizations import puncture_even_colouring, twisted_doubled_colouring
from wild_numbers.round_robin import forest_from_partition, round_robin_colouring
from wild_numbers.verifier import verify_wild_set


class TestA13(unittest.TestCase):
    def test_rainbow_four_sets(self) -> None:
        for m in (
            round_robin_colouring(13),
            puncture_even_colouring(14, twisted_doubled_colouring(7)),
        ):
            ec = canonical_edge_colouring_k13(m)
            sum_k = sum(
                sum(1 for a, b in itertools.combinations(D, 2) if ec[(a, b)] in set(D))
                for D in itertools.combinations(range(13), 4)
            )
            self.assertEqual(sum_k, 780)
            self.assertGreaterEqual(len(rainbow_four_sets_k13(ec, max_k=1)), 130)

    def test_bad_triples_match_verifier(self) -> None:
        m = puncture_even_colouring(14, twisted_doubled_colouring(7))
        ec = canonical_edge_colouring_k13(m)
        r_sets = rainbow_four_sets_k13(ec, max_k=1)
        k0_d = next(D for D, k in r_sets if k == 0)
        k1_d = next(D for D, k in r_sets if k == 1)

        for D, expected_k in ((k0_d, 0), (k1_d, 1)):
            bad, k_val = bad_triples_for_rainbow_d(ec, D)
            self.assertEqual(k_val, expected_k)
            self.assertLessEqual(len(bad), 34 + expected_k)
            W = sorted(set(range(13)) - set(D))
            for A, B, C in splits_of_nine(W):
                pred = (A not in bad) and (B not in bad) and (C not in bad)
                edges = forest_from_partition(13, [list(D), list(A), list(B), list(C)])
                res = verify_wild_set(13, m, edges, check_colouring=False)
                self.assertEqual(res.is_colour_connecting, pred)

    def test_orbit_counts(self) -> None:
        self.assertEqual(len(get_cube_family("k0_N").orbits), 773)
        self.assertEqual(len(get_cube_family("k1_Hw").orbits), 1400)
        self.assertEqual(len(get_cube_family("k1_Nw").orbits), 1153)

    def test_drat_checker(self) -> None:
        c_src = ROOT / "scripts" / "drat_checker.c"
        bin_dir = ROOT / ".cache" / "bin"
        bin_dir.mkdir(parents=True, exist_ok=True)
        exe = bin_dir / ("drat_checker.exe" if os.name == "nt" else "drat_checker")
        if not exe.exists() or exe.stat().st_mtime < c_src.stat().st_mtime:
            cc = os.environ.get("CC", "gcc")
            res = subprocess.run(
                [cc, "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", str(c_src), "-o", str(exe)],
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, msg=res.stderr)

        def check_proof(clauses: list[list[int]], nv: int, proof: list[str]) -> int:
            with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
                tf.write(f"p cnf {nv} {len(clauses)}\n")
                for cl in clauses:
                    tf.write(" ".join(map(str, cl)) + " 0\n")
                path = tf.name
            try:
                inp = ("\n".join(proof) + "\n").encode("ascii")
                return subprocess.run([str(exe), path, "-"], input=inp, capture_output=True).returncode
            finally:
                Path(path).unlink(missing_ok=True)

        self.assertEqual(check_proof([[1, 2], [-1, 2]], 2, ["0"]), 1)
        self.assertEqual(check_proof([[1], [-1]], 1, []), 1)
        self.assertEqual(
            check_proof([[1, 2], [-1, 2], [1, -2], [-1, -2]], 3, ["3 0", "1 0", "-1 0", "0"]),
            0,
        )

        base = build_a13_base(0)
        extra, nv, _ = build_cube_clauses(base, get_cube_family("k0_N"), 0)
        all_cl = base.clauses + extra
        with Solver(name="cadical195", bootstrap_with=all_cl, with_proof=True) as s:
            self.assertFalse(s.solve())
            prf = s.get_proof()
        self.assertEqual(check_proof(all_cl, nv, prf), 0)
        self.assertEqual(check_proof(all_cl, nv, [*prf[: len(prf) // 2], "0"]), 1)
        self.assertEqual(check_proof([[1, 2]], 2, ["-1 0", "-2 0", "0"]), 1)

        # Core non-RUP RAT test: deleting [1, 2] forces "0" to depend on RAT unit "4 0",
        # exercising backward-RUP bailout -> forward RAT fallback (rat_steps=1), while invalid RAT fails.
        xor_unsat = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        self.assertEqual(
            check_proof(xor_unsat, 4, ["4 0", "-4 1 2 0", "d 1 2 0", "-1 0", "-2 0", "0"]),
            0,
        )
        self.assertEqual(check_proof([[1, 2], [-1, -2]], 2, ["1 0", "2 0", "0"]), 1)

        # Malformed tokens (glued delimiters / integer overflow) must reject in both fast & slow paths.
        pad = " " * 32
        for bad_step in ("1-2 0", "d1 2 0", "999999999999 0", "-999999999999 0"):
            self.assertEqual(check_proof(xor_unsat, 2, [bad_step, "0"]), 1)
            self.assertEqual(check_proof(xor_unsat, 2, [bad_step + pad, "0"]), 1)


if __name__ == "__main__":
    unittest.main()
