# Wild Numbers of Complete Graphs (`wild-numbers-kn`)

Verification code, standalone C11 DRAT checker, exact-rational audit scripts, and certified SAT ledger for:

> **A Universal *b*(*n*) + 1 Bound and DRAT-Certified Resolution of *K*<sub>13</sub>, *K*<sub>14</sub> for Wild Numbers of Complete Graphs**  
> Arian Y. Naeeni (December 2026) — [paper.pdf](paper/paper.pdf)

## Summary

For a minimum proper edge colouring *c* = (*M*<sub>0</sub>, ..., *M*<sub>*k*−1</sub>) of *K<sub>n</sub>* (*n* ≥ 3), the **wild number** wld<sub>*c*</sub>(*K<sub>n</sub>*) is the minimum size of an edge set *W* ⊆ *E*(*K<sub>n</sub>*) such that (*V*(*K<sub>n</sub>*), *M<sub>i</sub>* ∪ *W*) is connected for every colour *i*. Dawkins, Nappo, Tong, and Zimbizi ([arXiv:2610.22142](https://arxiv.org/abs/2610.22142)) proved wld<sub>*c*</sub>(*K<sub>n</sub>*) ≥ *b*(*n*) := ⌊4⌈*n*/2⌉/3⌋, settled 3 ≤ *n* ≤ 12, proved upper bounds of *n* − 2 (odd *n*) and *n* − 3 (even *n*), and conjectured wld<sub>*c*</sub>(*K<sub>n</sub>*) = *b*(*n*) for all *n* ≥ 3 and all *c* (Conjecture 6.1).

This repository verifies two unconditional results holding for **every** minimum proper edge colouring *c*:

1. **Theorem 1.2 (Universal *b*(*n*) + 1 bound):** *b*(*n*) ≤ wld<sub>*c*</sub>(*K<sub>n</sub>*) ≤ *b*(*n*) + 1 for all *n* ≥ 3 and all *c* (recovering +0 directly on *n* ∈ {3, ..., 8, 11, 12}). The proof uses a simultaneous two-colour bridge lemma on quotient multigraphs, exact `Fraction` evaluation on odd 7 ≤ *n* ≤ 199 (max *E*\*(*n*)/2 = *E*\*(27)/2 = 501633/185725 < 3), and a strictly decreasing rational tail bound *U*<sub>tail</sub>(201) < 2.
2. **Theorem 1.3 (*K*<sub>13</sub> and *K*<sub>14</sub>):** wld<sub>*c*</sub>(*K*<sub>13</sub>) = wld<sub>*c*</sub>(*K*<sub>14</sub>) = 9 for all *c*, proved via the rainbow 4-set reduction (`A13`), an Orbit–Stabilizer decomposition into 3,326 cubes (773 `k0_N`, 1,400 `k1_Hw`, 1,153 `k1_Nw`), and `CaDiCaL 1.9.5` DRAT proofs checked on-the-fly by `scripts/drat_checker.c` (3,201,948,836 steps verified).

Combined with the Lean-formalized LLL result for *n* ≥ 155 (Solved Conjectures catalogue, not yet peer-reviewed) and even-from-odd puncturing (Proposition 2.2), Theorem 1.3 reduces Conjecture 6.1 to the 70 odd orders 15 ≤ *n* ≤ 153.

## Reproducing the Checks

Requires Python ≥ 3.11, `python-sat`, and a C11 compiler (`gcc` or `CC`).

```bash
pip install -e ".[dev]"

# Unit tests
python -m pytest -v

# Theorem 1.2 audit (exact Fraction checks on 7 <= n <= 199, tail bound, exhaustive small means)
python scripts/audit_universal_plus_one.py

# Theorem 1.3 reduction & Orbit-Stabilizer audit
python scripts/audit_a13_reduction.py

# Check the 3,326-cube SHA-256 ledger and re-solve + DRAT-verify 3 random cubes
python scripts/verify_a13_ledger.py --spot-check 3
```

To re-run all 3,326 cubes from scratch (~105 minutes wall-clock on 18 workers; 16.31 solve core-hours + 11.45 checking core-hours):

```bash
python scripts/run_a13_drat_cubes.py --workers 8
```

## Layout

```text
paper/
  paper.pdf                          Manuscript
src/wild_numbers/
  verifier.py                        Stdlib-only BFS connectivity verifier
  round_robin.py                     Colourings, bounds, and forest helpers
  factorizations.py                  Non-cyclic 1-factorizations and puncturing
  a13.py                             A13 CNF encoder and star-orbit generator
scripts/
  drat_checker.c                     Standalone C11 backward-core RUP/RAT DRAT checker
  audit_universal_plus_one.py        Theorem 1.2 verification script
  audit_a13_reduction.py             Theorem 1.3 reduction and symmetry audit
  verify_a13_ledger.py               Ledger checker and DRAT spot re-verifier
  run_a13_drat_cubes.py              Parallel CaDiCaL + piped DRAT runner
tests/
  test_core.py, test_a13.py          Unit tests
results/
  a13_certified_ledger.jsonl         3,326-cube SHA-256 certified ledger
  a13_run_summary.json               Timing and DRAT step totals
```

## Methodology

The author directed the mathematical strategy and verified all analytical proofs by hand; AI tools were used as an assistant for computational exploration, code scaffolding, and manuscript drafting. All finite rational bounds use exact Python `Fraction` arithmetic; the `A13` bad-triple characterization (cross-checked exhaustively against a direct BFS connectivity checker, `verifier.py`) and Orbit–Stabilizer counts are checked by audit scripts; and all 3,326 SAT proofs were verified by `scripts/drat_checker.c`.
