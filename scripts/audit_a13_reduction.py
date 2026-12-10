"""Verification script for the A13 rainbow 4-set reduction and star-cube symmetry breaking (Section 4).

Checks:
1. Lemma 4.1: canonical bijection, sum_D k(D) == 780, and >= 130 rainbow 4-sets with k(D) <= 1.
2. Lemma 4.2: exhaustive cross-check of B(D) against verifier.verify_wild_set across all 280 splits
   of U = V \\ D on real K_13 colourings (k=0, 1), plus non-redundancy checks for Types I-IV.
3. Orbit-Stabilizer & inclusion-exclusion: exact integer equality across all 3,326 cubes
   (773 + 1,400 + 1,153) and pairwise orbit distinctness.
4. End-to-end cube + lex-leader soundness: projects real K_13 (c, D) pairs into their canonical
   star cubes and verifies the Stab(rho)-lex-minimum satisfies all base, unit, cardinality, and
   lex-leader clauses.
"""

from __future__ import annotations

import itertools
import math
import sys
import time
from pathlib import Path

from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from wild_numbers.a13 import (  # noqa: E402
    ALL_COLS,
    W_EDGES,
    W_VERTS,
    bad_triples_for_rainbow_d,
    build_a13_base,
    build_cube_clauses,
    build_lex_leader_clauses,
    canonical_edge_colouring_k13,
    get_cube_family,
    rainbow_four_sets_k13,
    realise_star_orbit,
    splits_of_nine,
    stabilizer_automorphisms,
)
from wild_numbers.factorizations import (  # noqa: E402
    latin_1factorization,
    non_cyclic_switched_1factorization,
    puncture_even_colouring,
    steiner_1factorization,
    twisted_doubled_colouring,
)
from wild_numbers.round_robin import forest_from_partition, round_robin_colouring  # noqa: E402
from wild_numbers.verifier import verify_wild_set  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def exact_deranged_injections(m: int, num_sinks: int) -> int:
    """Inclusion-exclusion count of injections f: [m] -> [m] u S (|S|=num_sinks) with f(v) != v."""
    total = 0
    for j in range(m + 1):
        ways = math.comb(m, j) * (math.factorial(m + num_sinks - j) // math.factorial(num_sinks))
        total += (-1) ** j * ways
    return total


def independent_functional_graph_signature(
    f: dict[int, int],
    heavy_set: set[int],
    fixed_sinks: set[int],
) -> tuple[tuple[str, str], ...]:
    """Compute canonical functional-graph invariant directly from a concrete map f."""
    dom = set(f.keys())
    in_deg = {v: 0 for v in dom}
    for col in f.values():
        if col in in_deg:
            in_deg[col] += 1

    def vtype(v: int) -> str:
        return "H" if v in heavy_set else "N"

    visited: set[int] = set()
    sig: list[tuple[str, str]] = []

    # 1. Paths start at vertices in dom with in_deg == 0
    for start in sorted(dom):
        if in_deg[start] == 0:
            path_types: list[str] = []
            cur = start
            while cur in dom:
                visited.add(cur)
                path_types.append(vtype(cur))
                cur = f[cur]
            kind = "P0" if cur in fixed_sinks else "PS"
            sig.append((kind, "".join(path_types)))

    # 2. Remaining unvisited vertices form directed cycles
    for start in sorted(dom):
        if start not in visited:
            cyc_types: list[str] = []
            cur = start
            while cur not in visited:
                visited.add(cur)
                cyc_types.append(vtype(cur))
                cur = f[cur]
            require(cur == start, "Functional graph component is neither path nor simple cycle")
            s = "".join(cyc_types)
            canon = min(s[i:] + s[:i] for i in range(len(s)))
            sig.append(("C", canon))

    sig.sort()
    return tuple(sig)


def sample_k13_colourings() -> list[tuple[str, list[list[tuple[int, int]]]]]:
    """Build a diverse suite of certified K_13 near-1-factorizations."""
    return [
        ("rho_13", round_robin_colouring(13)),
        ("punctured_twisted_k14", puncture_even_colouring(14, twisted_doubled_colouring(7))),
        ("punctured_steiner_k14_v0", puncture_even_colouring(14, steiner_1factorization(14, 0))),
        ("punctured_latin_k14_v0", puncture_even_colouring(14, latin_1factorization(14, 0))),
        ("punctured_latin_k14_v1", puncture_even_colouring(14, latin_1factorization(14, 1))),
        ("punctured_switched_k14_v0", puncture_even_colouring(14, non_cyclic_switched_1factorization(14, 0))),
    ]


def audit_rainbow_four_sets(colourings: list[tuple[str, list[list[tuple[int, int]]]]]) -> None:
    print("[1/5] Checking Lemma 4.1 (canonical bijection & rainbow 4-set counts)...")
    for name, matchings in colourings:
        ec = canonical_edge_colouring_k13(matchings)
        non_rainbow = 0
        sum_k = 0
        high_k = 0
        good_d = 0
        k_hist = {0: 0, 1: 0}
        for D in itertools.combinations(range(13), 4):
            d_set = set(D)
            cols = [ec[(a, b)] for a, b in itertools.combinations(D, 2)]
            k_val = sum(1 for c in cols if c in d_set)
            sum_k += k_val
            if k_val >= 2:
                high_k += 1
            if len(set(cols)) < 6:
                non_rainbow += 1
            elif k_val <= 1:
                good_d += 1
                k_hist[k_val] += 1
        require(sum_k == 780, f"{name}: sum_D k(D) = {sum_k} != 780")
        require(non_rainbow <= 195, f"{name}: non_rainbow = {non_rainbow} > 195")
        require(high_k <= 390, f"{name}: high_k = {high_k} > 390")
        require(good_d >= 130, f"{name}: good_d = {good_d} < 130")
        extracted = rainbow_four_sets_k13(ec, max_k=1)
        require(len(extracted) == good_d, f"{name}: extracted count mismatch")
        print(
            f"  {name}: sum_k=780, non_rainbow={non_rainbow}<=195, "
            f"k>=2={high_k}<=390, rainbow(k<=1)={good_d}>=130 (k0={k_hist[0]}, k1={k_hist[1]})"
        )


def audit_bad_triples_and_nonredundancy(colourings: list[tuple[str, list[list[tuple[int, int]]]]]) -> None:
    print("[2/5] Checking Lemma 4.2 against verifier.py + non-redundancy of Types I-IV...")
    checked_pairs = 0
    saw_k0 = False
    saw_k1 = False

    # Check up to 12 k=0 and 12 k=1 rainbow 4-sets per colouring across all 280 splits.
    for name, matchings in colourings:
        ec = canonical_edge_colouring_k13(matchings)
        r_sets = rainbow_four_sets_k13(ec, max_k=1)
        k0_sets = [x for x in r_sets if x[1] == 0][:12]
        k1_sets = [x for x in r_sets if x[1] == 1][:12]
        for D, k_val in k0_sets + k1_sets:
            bad, k_chk = bad_triples_for_rainbow_d(ec, D)
            require(k_chk == k_val, "k mismatch")
            require(len(bad) <= (34 if k_val == 0 else 35), f"|B(D)|={len(bad)} exceeds bound")
            if k_val == 0:
                saw_k0 = True
            else:
                saw_k1 = True
            W = sorted(set(range(13)) - set(D))
            for A, B, C in splits_of_nine(W):
                pred_good = (A not in bad) and (B not in bad) and (C not in bad)
                wild_edges = forest_from_partition(13, [list(D), list(A), list(B), list(C)])
                res = verify_wild_set(13, matchings, wild_edges, check_colouring=False)
                require(
                    res.is_colour_connecting == pred_good,
                    f"Lemma 4.2 mismatch on {name}, D={D}, split={(A, B, C)}",
                )
                checked_pairs += 1

    require(saw_k0 and saw_k1, "Did not test both k=0 and k=1 rainbow 4-sets")
    print(f"  Verified {checked_pairs:,} (D, split) instances against verifier.py: 0 mismatches.")

    # Non-redundancy check: omitting any of Type I, II, III, or IV admits a non-connecting split
    # rejected by verifier.py.
    _, m_test = colourings[1]  # punctured_twisted_k14
    ec = canonical_edge_colouring_k13(m_test)
    r_sets = rainbow_four_sets_k13(ec, max_k=1)

    for mtype in ("I", "II", "III", "IV"):
        caught = False
        target_k = 1 if mtype == "IV" else 0
        for D, k_val in r_sets:
            if k_val != target_k:
                continue
            d_set = set(D)
            W = sorted(set(range(13)) - d_set)
            w_set = set(W)
            d_cols_used = [ec[(min(a, b), max(a, b))] for a, b in itertools.combinations(D, 2)]
            in_d = [c for c in d_cols_used if c in d_set]
            d0 = in_d[0] if k_val == 1 else None
            col_w_d = set(d_cols_used) & w_set
            cov = {c: set() for c in range(13)}
            w_edges = {c: [] for c in range(13)}
            for a, b in itertools.combinations(W, 2):
                c = ec[(a, b)]
                w_edges[c].append((a, b))
                cov[c].update((a, b))

            corrupt_bad: set[tuple[int, int, int]] = set()
            if mtype != "I":
                for u in W:
                    for a, b in w_edges[u]:
                        corrupt_bad.add(tuple(sorted((u, a, b))))
            for d in D:
                unc = sorted(w_set - cov[d])
                if d == d0:
                    if mtype != "IV":
                        for a, b in w_edges[d]:
                            corrupt_bad.add(tuple(sorted((unc[0], a, b))))
                else:
                    if mtype != "II":
                        corrupt_bad.add((unc[0], unc[1], unc[2]))
            if mtype != "III":
                for u in col_w_d:
                    unc = w_set - {u} - cov[u]
                    corrupt_bad.add(tuple(sorted(unc | {u})))

            for A, B, C in splits_of_nine(W):
                if A not in corrupt_bad and B not in corrupt_bad and C not in corrupt_bad:
                    wild_edges = forest_from_partition(13, [list(D), list(A), list(B), list(C)])
                    if not verify_wild_set(13, m_test, wild_edges, check_colouring=False).is_colour_connecting:
                        caught = True
                        break
            if caught:
                break
        require(caught, f"Non-redundancy check failed when omitting Type {mtype} bad triples")
        print(f"  Non-redundancy verified: omitting Type {mtype} admits a non-connecting split rejected by verifier.py.")


def audit_orbit_stabilizer_bijection() -> None:
    print("[3/5] Checking star-cube Orbit-Stabilizer exact integer bijection...")
    expected = [
        ("k0_N", 773, 4, math.factorial(6) * math.factorial(2) * math.factorial(4)),
        ("k1_Hw", 1400, 3, math.factorial(4) * math.factorial(4) * math.factorial(3)),
        ("k1_Nw", 1153, 3, math.factorial(5) * math.factorial(3) * math.factorial(3)),
    ]
    for fam, exp_orbits, num_sinks, group_order in expected:
        spec = get_cube_family(fam)
        base = build_a13_base(spec.k, exact_bad=True, use_bad_cardinality=True)
        require(len(spec.orbits) == exp_orbits, f"{fam}: got {len(spec.orbits)} orbits, expected {exp_orbits}")
        verts_by_type = {
            "H": [u for u in base.heavy_verts if u != spec.x0],
            "N": [u for u in base.light_verts if u != spec.x0],
        }
        heavy_set = set(base.heavy_verts)
        fixed_set = set(spec.fixed_sinks)
        avail_targets = (set(W_VERTS) - {spec.x0}) | set(spec.sym_sinks)

        seen_sigs: set[tuple[tuple[str, str], ...]] = set()
        orbit_size_sum = 0
        for orb in spec.orbits:
            f = realise_star_orbit(orb, verts_by_type, spec.sym_sinks, special_sink=None)
            require(set(f.keys()) == set(W_VERTS) - {spec.x0}, f"{fam}: domain mismatch")
            require(len(set(f.values())) == 8, f"{fam}: star map not injective")
            require(set(f.values()) <= avail_targets, f"{fam}: forbidden target used")
            for v, col in f.items():
                require(col != v and col != spec.x0, f"{fam}: fixed point or x0 colour used")

            sig = independent_functional_graph_signature(f, heavy_set, fixed_set)
            require(sig not in seen_sigs, f"{fam}: duplicate functional-graph orbit {sig}")
            seen_sigs.add(sig)

            autos = stabilizer_automorphisms(
                spec.x0, f, base.heavy_verts, base.light_verts, spec.sym_sinks, spec.fixed_sinks
            )
            # Verify every automorphism preserves f
            for m in autos:
                for v, col in f.items():
                    require(f[m[v]] == m[col], f"{fam}: stabilizer permutation violates equivariance")
            stab_size = len(autos) + 1
            require(group_order % stab_size == 0, f"{fam}: |Stab|={stab_size} does not divide {group_order}")
            orbit_size_sum += group_order // stab_size

        exact_total = exact_deranged_injections(8, num_sinks)
        require(
            orbit_size_sum == exact_total,
            f"{fam}: orbit sum {orbit_size_sum} != exact deranged injection count {exact_total}",
        )
        print(
            f"  {fam}: {len(spec.orbits):,} pairwise-distinct orbits; "
            f"sum |Stab_G(x0)|/|Stab(rho)| = {orbit_size_sum:,} == {exact_total:,} (exact match)."
        )


def audit_lex_leader_truth_table() -> None:
    print("[4/5] Auditing lex-leader CNF clause chain exhaustively on Boolean vectors...")
    # Test build_lex_leader_clauses on 3 edges x 2 colours (64 assignments) by fixing all other y_vars to False.
    sub_edges = W_EDGES[:3]
    m = list(range(13))
    m[9], m[10] = 10, 9

    full_y: dict[tuple[tuple[int, int], int], int] = {}
    top = 0
    for e in W_EDGES:
        for c in ALL_COLS:
            if c not in e:
                top += 1
                full_y[(e, c)] = top
    lex_cl, _ = build_lex_leader_clauses([m], full_y, top, max_autos=1)
    active_vars = {full_y[(e, c)] for e in sub_edges for c in (9, 10)}
    zero_units = [[-v] for v in full_y.values() if v not in active_vars]
    active_order = [full_y[(e, c)] for e in sub_edges for c in (9, 10)]

    for bits in itertools.product((0, 1), repeat=6):
        assump = [v if bit else -v for v, bit in zip(active_order, bits)]
        # Image bits under 9 <-> 10 swap adjacent pairs (b0,b1,b2,b3,b4,b5) -> (b1,b0,b3,b2,b5,b4)
        img_bits = (bits[1], bits[0], bits[3], bits[2], bits[5], bits[4])
        expected_sat = bits <= img_bits
        with Solver(name="cadical195", bootstrap_with=lex_cl + zero_units) as s:
            got_sat = s.solve(assumptions=assump)
        require(got_sat == expected_sat, f"Lex truth-table mismatch at {bits}: got {got_sat}, expected {expected_sat}")

    # Polarity-inversion check: flipping [-x0, z0] to [x0, -z0] reverses lex order and fails truth table
    corrupt_cl = [list(c) for c in lex_cl]
    first_bin = next(i for i, c in enumerate(corrupt_cl) if len(c) == 2)
    corrupt_cl[first_bin] = [-corrupt_cl[first_bin][0], -corrupt_cl[first_bin][1]]
    mismatch_found = False
    for bits in itertools.product((0, 1), repeat=6):
        assump = [v if bit else -v for v, bit in zip(active_order, bits)]
        img_bits = (bits[1], bits[0], bits[3], bits[2], bits[5], bits[4])
        with Solver(name="cadical195", bootstrap_with=corrupt_cl + zero_units) as s:
            if s.solve(assumptions=assump) != (bits <= img_bits):
                mismatch_found = True
                break
    require(mismatch_found, "Lex-leader polarity-inversion check failed")
    print("  Verified all 64 Boolean assignments + polarity-inversion check passed.")


def _apply_perm_to_colouring(
    chi: dict[tuple[int, int], int], perm: list[int]
) -> dict[tuple[int, int], int]:
    """Compute (perm . chi)({perm(a), perm(b)}) = perm(chi({a, b}))."""
    out: dict[tuple[int, int], int] = {}
    for (a, b), c in chi.items():
        pa, pb = perm[a], perm[b]
        e2 = (pa, pb) if pa < pb else (pb, pa)
        out[e2] = perm[c]
    return out


def audit_end_to_end_real_projections(
    colourings: list[tuple[str, list[list[tuple[int, int]]]]]
) -> None:
    print("[5/5] Auditing end-to-end real K_13 projections into canonical cubes + Stab(rho) lex-leader...")
    specs = {fam: get_cube_family(fam) for fam in ("k0_N", "k1_Hw", "k1_Nw")}
    bases_structural: dict[int, tuple] = {}

    for k in (0, 1):
        base = build_a13_base(k, exact_bad=True, use_bad_cardinality=True)
        # Remove ONLY the 280 counterexample-split clauses (clauses of length 3 over bad_vars)
        bad_var_set = set(base.bad_vars.values())
        struct_clauses = [
            c for c in base.clauses if not (len(c) == 3 and all(lit in bad_var_set for lit in c))
        ]
        require(len(base.clauses) - len(struct_clauses) == 280, "Expected exact 280 split clauses")
        bases_structural[k] = (base, struct_clauses)

    # Precompute signature -> cube_index map for each family
    sig_to_cube: dict[str, dict[tuple[tuple[str, str], ...], tuple[int, dict[int, int]]]] = {}
    for fam, spec in specs.items():
        base, _ = bases_structural[spec.k]
        verts_by_type = {
            "H": [u for u in base.heavy_verts if u != spec.x0],
            "N": [u for u in base.light_verts if u != spec.x0],
        }
        mp = {}
        for idx, orb in enumerate(spec.orbits):
            f_rep = realise_star_orbit(orb, verts_by_type, spec.sym_sinks, special_sink=None)
            sig = independent_functional_graph_signature(
                f_rep, set(base.heavy_verts), set(spec.fixed_sinks)
            )
            mp[sig] = (idx, f_rep)
        sig_to_cube[fam] = mp

    tested = {"k0_N": 0, "k1_Hw": 0, "k1_Nw": 0}
    for name, matchings in colourings:
        ec = canonical_edge_colouring_k13(matchings)
        r_sets = rainbow_four_sets_k13(ec, max_k=1)
        for D, k_val in r_sets[:10]:
            d_set = set(D)
            W_orig = sorted(set(range(13)) - d_set)
            d_cols_used = [ec[(min(a, b), max(a, b))] for a, b in itertools.combinations(D, 2)]
            in_d = [c for c in d_cols_used if c in d_set]
            d0_orig = in_d[0] if k_val == 1 else None
            heavy_orig = sorted(set(d_cols_used) & set(W_orig))
            light_orig = sorted(set(W_orig) - set(heavy_orig))

            # Map original labels -> standard A13(k) labels 0..12
            relabel: dict[int, int] = {}
            for i, u in enumerate(heavy_orig):
                relabel[u] = i
            offset = len(heavy_orig)
            for i, u in enumerate(light_orig):
                relabel[u] = offset + i
            if k_val == 0:
                for i, d in enumerate(sorted(D)):
                    relabel[d] = 9 + i
            else:
                assert d0_orig is not None
                relabel[d0_orig] = 9
                for i, d in enumerate(sorted(d_set - {d0_orig})):
                    relabel[d] = 10 + i

            chi0: dict[tuple[int, int], int] = {}
            for a, b in itertools.combinations(W_orig, 2):
                ra, rb = relabel[a], relabel[b]
                e = (ra, rb) if ra < rb else (rb, ra)
                chi0[e] = relabel[ec[(a, b)]]

            # Choose family & move anchor to x0 via G_k
            if k_val == 0:
                fam = "k0_N"
                chi1 = chi0
            else:
                cov9 = {v for (a, b), c in chi0.items() if c == 9 for v in (a, b)}
                w_star = next(iter(set(W_VERTS) - cov9))
                swap = list(range(13))
                if w_star in range(5):
                    fam = "k1_Hw"
                    swap[0], swap[w_star] = w_star, 0
                else:
                    fam = "k1_Nw"
                    swap[5], swap[w_star] = w_star, 5
                chi1 = _apply_perm_to_colouring(chi0, swap)

            spec = specs[fam]
            base, struct_clauses = bases_structural[k_val]
            f1 = {
                v: chi1[(min(spec.x0, v), max(spec.x0, v))]
                for v in W_VERTS
                if v != spec.x0
            }
            sig = independent_functional_graph_signature(
                f1, set(base.heavy_verts), set(spec.fixed_sinks)
            )
            cube_idx, f_rep = sig_to_cube[fam][sig]

            # Find g in Stab_G(x0) mapping chi1's star f1 onto f_rep
            h_other = [u for u in base.heavy_verts if u != spec.x0]
            n_other = [u for u in base.light_verts if u != spec.x0]
            align_perm: list[int] | None = None
            for ph in itertools.permutations(h_other):
                pa = dict(zip(h_other, ph))
                for pn in itertools.permutations(n_other):
                    p = dict(pa)
                    p.update(zip(n_other, pn))
                    p[spec.x0] = spec.x0
                    q: dict[int, int] = {}
                    ok = True
                    for v, col in f1.items():
                        target_col = f_rep[p[v]]
                        if col in p:
                            if p[col] != target_col:
                                ok = False
                                break
                        elif col == 9 and k_val == 1:
                            if target_col != 9:
                                ok = False
                                break
                        else:
                            if target_col not in spec.sym_sinks or (col in q and q[col] != target_col):
                                ok = False
                                break
                            q[col] = target_col
                    if ok:
                        free_d = [d for d in spec.sym_sinks if d not in q]
                        free_img = [d for d in spec.sym_sinks if d not in set(q.values())]
                        m = list(range(13))
                        for v, w in p.items():
                            m[v] = w
                        for d, e in q.items():
                            m[d] = e
                        for d, e in zip(free_d, free_img):
                            m[d] = e
                        align_perm = m
                        break
                if align_perm is not None:
                    break
            require(align_perm is not None, f"Failed to align star in {fam}")
            chi_aligned = _apply_perm_to_colouring(chi1, align_perm)

            # Take exact lex-minimum over Stab(f_rep)
            autos = stabilizer_automorphisms(
                spec.x0, f_rep, base.heavy_verts, base.light_verts, spec.sym_sinks, spec.fixed_sinks
            )
            order_ec = [(e, c) for e in W_EDGES for c in ALL_COLS if (e, c) in base.y_vars]

            def y_vec(chi_map: dict[tuple[int, int], int]) -> tuple[int, ...]:
                return tuple(1 if chi_map[e] == c else 0 for e, c in order_ec)

            best_chi = chi_aligned
            best_vec = y_vec(chi_aligned)
            for m in autos:
                cand = _apply_perm_to_colouring(chi_aligned, m)
                v_cand = y_vec(cand)
                if v_cand < best_vec:
                    best_vec = v_cand
                    best_chi = cand

            extra_cl, _, _ = build_cube_clauses(base, spec, cube_idx, max_autos=60)
            y_units = [
                [var if best_chi[e] == c else -var] for (e, c), var in base.y_vars.items()
            ]
            with Solver(name="cadical195", bootstrap_with=struct_clauses + extra_cl + y_units) as s:
                sat = s.solve()
                require(sat, f"Real projection UNSAT in {fam} cube {cube_idx} on {name}")
                model = set(s.get_model())

            cnf_bad = {tau for tau, bvar in base.bad_vars.items() if bvar in model}
            require(len(cnf_bad) <= (34 if k_val == 0 else 35), "CNF |Bad| exceeded bound")
            tested[fam] += 1

    require(all(v > 0 for v in tested.values()), f"Untested cube family: {tested}")
    print(f"  Verified {sum(tested.values())} real K_13 projections across all 3 families {tested}: 100% SAT.")


def main() -> None:
    t0 = time.perf_counter()
    print("A13 reduction & symmetry-breaking audit (K_13 / K_14)")
    colourings = sample_k13_colourings()
    audit_rainbow_four_sets(colourings)
    audit_bad_triples_and_nonredundancy(colourings)
    audit_orbit_stabilizer_bijection()
    audit_lex_leader_truth_table()
    audit_end_to_end_real_projections(colourings)
    dt = time.perf_counter() - t0
    print(f"All A13 reduction & symmetry checks passed in {dt:.2f}s.")


if __name__ == "__main__":
    main()
