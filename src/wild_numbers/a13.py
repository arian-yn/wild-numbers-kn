"""A13(k) reduction, star-orbit generator, and cube CNF builder for K_13 / K_14 (Section 4)."""

from __future__ import annotations

import itertools
import random
from collections.abc import Sequence
from dataclasses import dataclass

from pysat.card import CardEnc, EncType

W_VERTS: tuple[int, ...] = tuple(range(9))
D_COLS: tuple[int, ...] = (9, 10, 11, 12)
ALL_COLS: tuple[int, ...] = tuple(range(13))
W_EDGES: tuple[tuple[int, int], ...] = tuple(itertools.combinations(W_VERTS, 2))
W_TRIPLES: tuple[tuple[int, int, int], ...] = tuple(itertools.combinations(W_VERTS, 3))


def canonical_edge_colouring_k13(
    matchings: Sequence[Sequence[tuple[int, int]]],
) -> dict[tuple[int, int], int]:
    """Relabel a minimum proper edge colouring of K_13 so colour u misses vertex u."""
    if len(matchings) != 13:
        raise ValueError(f"Expected 13 colour classes on K_13, got {len(matchings)}")
    all_verts = set(range(13))
    edge_to_col: dict[tuple[int, int], int] = {}
    seen_byes: set[int] = set()
    for m in matchings:
        if len(m) != 6:
            raise ValueError(f"Expected 6 edges per near-1-factor on K_13, got {len(m)}")
        covered = {v for a, b in m for v in (a, b)}
        missed = all_verts - covered
        if len(missed) != 1:
            raise ValueError("Invalid matching on K_13")
        bye = next(iter(missed))
        if bye in seen_byes:
            raise ValueError(f"Duplicate bye vertex {bye}")
        seen_byes.add(bye)
        for a, b in m:
            e = (a, b) if a < b else (b, a)
            edge_to_col[e] = bye
    if len(edge_to_col) != 78:
        raise ValueError(f"Expected 78 coloured edges on K_13, got {len(edge_to_col)}")
    return edge_to_col


def rainbow_four_sets_k13(
    edge_col: dict[tuple[int, int], int],
    max_k: int = 1,
) -> list[tuple[tuple[int, int, int, int], int]]:
    """Return all rainbow 4-subsets D of V(K_13) with k(D) <= max_k."""
    out: list[tuple[tuple[int, int, int, int], int]] = []
    for D in itertools.combinations(range(13), 4):
        d_set = set(D)
        cols = [edge_col[(a, b)] for a, b in itertools.combinations(D, 2)]
        if len(set(cols)) == 6:
            k_val = sum(1 for c in cols if c in d_set)
            if k_val <= max_k:
                out.append((D, k_val))
    return out


def bad_triples_for_rainbow_d(
    edge_col: dict[tuple[int, int], int],
    D: Sequence[int],
) -> tuple[set[tuple[int, int, int]], int]:
    """Compute the bad-triple set B(D) subseteq C(W, 3) for a rainbow 4-set D (Lemma 4.2)."""
    d_set = set(D)
    if len(d_set) != 4:
        raise ValueError("D must have size 4")
    W = sorted(set(range(13)) - d_set)
    w_set = set(W)
    d_cols_used = [edge_col[(min(a, b), max(a, b))] for a, b in itertools.combinations(D, 2)]
    if len(set(d_cols_used)) != 6:
        raise ValueError("D is not rainbow")
    in_d = [c for c in d_cols_used if c in d_set]
    k_val = len(in_d)
    if k_val > 1:
        raise ValueError(f"Expected k(D) <= 1, got {k_val}")
    d0 = in_d[0] if k_val == 1 else None
    col_w_d = set(d_cols_used) & w_set

    w_edges_by_col: dict[int, list[tuple[int, int]]] = {c: [] for c in range(13)}
    cov_by_col: dict[int, set[int]] = {c: set() for c in range(13)}
    for a, b in itertools.combinations(W, 2):
        c = edge_col[(a, b)]
        w_edges_by_col[c].append((a, b))
        cov_by_col[c].add(a)
        cov_by_col[c].add(b)

    bad: set[tuple[int, int, int]] = set()
    # Type I: {u} u e for u in W and e in M_u|_W
    for u in W:
        for a, b in w_edges_by_col[u]:
            bad.add(tuple(sorted((u, a, b))))
    # Type II & Type IV: D-colours
    for d in D:
        unc = sorted(w_set - cov_by_col[d])
        if d == d0:
            if len(unc) != 1:
                raise AssertionError(f"Expected |unc(d0)| == 1, got {len(unc)}")
            w_star = unc[0]
            for a, b in w_edges_by_col[d]:
                bad.add(tuple(sorted((w_star, a, b))))
        else:
            if len(unc) != 3:
                raise AssertionError(f"Expected |unc(d)| == 3, got {len(unc)}")
            bad.add((unc[0], unc[1], unc[2]))
    # Type III: {u} u unc_W(u) for heavy u in col_W(D)
    for u in col_w_d:
        unc = w_set - {u} - cov_by_col[u]
        if len(unc) != 2:
            raise AssertionError(f"Expected |unc(u)| == 2, got {len(unc)}")
        bad.add(tuple(sorted(unc | {u})))

    return bad, k_val


def splits_of_nine(verts: Sequence[int]) -> list[tuple[tuple[int, int, int], ...]]:
    """Return all 280 unordered partitions of a 9-element sequence into three 3-tuples."""
    v = tuple(sorted(verts))
    if len(v) != 9:
        raise ValueError("Expected 9 vertices")
    out: list[tuple[tuple[int, int, int], ...]] = []
    a0 = v[0]
    for p in itertools.combinations(v[1:], 2):
        A = (a0, p[0], p[1])
        rem = [x for x in v if x not in A]
        b0 = rem[0]
        for q in itertools.combinations(rem[1:], 2):
            B = (b0, q[0], q[1])
            C = tuple(x for x in rem if x not in B)
            out.append((A, B, C))
    return out


OrbitComponent = tuple[str, str]
StarOrbit = tuple[OrbitComponent, ...]


def _canon_cycle(s: str) -> str:
    return min(s[i:] + s[:i] for i in range(len(s)))


def enumerate_star_orbits(
    counts: dict[str, int],
    types: Sequence[str],
    num_interchangeable_sinks: int,
    has_special_sink: bool = False,
) -> list[StarOrbit]:
    """Enumerate canonical functional-graph orbits of f: W\\{x0} -> (W\\{x0}) u S."""
    maxlen = sum(counts.values())
    ends = ["S"] + (["0"] if has_special_sink else [])
    raw_comps: set[OrbitComponent] = set()
    for length in range(1, maxlen + 1):
        for tup in itertools.product(types, repeat=length):
            s = "".join(tup)
            for end in ends:
                raw_comps.add(("P" + end, s))
            if length >= 2 and _canon_cycle(s) == s:
                raw_comps.add(("C", s))
    comps = sorted(raw_comps)

    out: list[StarOrbit] = []
    rem = dict(counts)
    chosen: list[OrbitComponent] = []

    def rec(idx: int, n_paths: int, n_special: int) -> None:
        if all(v == 0 for v in rem.values()):
            out.append(tuple(chosen))
            return
        for j in range(idx, len(comps)):
            kind, s = comps[j]
            need = {t: s.count(t) for t in types}
            if any(need[t] > rem[t] for t in types):
                continue
            np_next = n_paths + (1 if kind == "PS" else 0)
            n0_next = n_special + (1 if kind == "P0" else 0)
            if np_next > num_interchangeable_sinks or n0_next > 1:
                continue
            for t in types:
                rem[t] -= need[t]
            chosen.append(comps[j])
            rec(j, np_next, n0_next)
            chosen.pop()
            for t in types:
                rem[t] += need[t]

    rec(0, 0, 0)
    return out


def realise_star_orbit(
    orbit: StarOrbit,
    verts_by_type: dict[str, Sequence[int]],
    sinks: Sequence[int],
    special_sink: int | None = None,
) -> dict[int, int]:
    """Realise a concrete star injection f: W\\{x0} -> (W\\{x0}) u S from its orbit code."""
    pools = {t: list(vs) for t, vs in verts_by_type.items()}
    sink_pool = list(sinks)
    f: dict[int, int] = {}
    for kind, s in orbit:
        vs = [pools[t].pop(0) for t in s]
        if kind == "C":
            for a, b in zip(vs, vs[1:] + vs[:1]):
                f[a] = b
        else:
            for a, b in zip(vs, vs[1:]):
                f[a] = b
            if kind == "P0":
                if special_sink is None:
                    raise ValueError("Special sink path requested without special_sink")
                f[vs[-1]] = special_sink
            else:
                f[vs[-1]] = sink_pool.pop(0)
    return f


def stabilizer_automorphisms(
    x0: int,
    f: dict[int, int],
    heavy_verts: Sequence[int],
    light_verts: Sequence[int],
    sym_sinks: Sequence[int],
    fixed_sinks: Sequence[int] = (),
) -> list[list[int]]:
    """Return all non-identity permutations m in Stab_G(x0) fixing the star f."""
    h_other = [u for u in heavy_verts if u != x0]
    n_other = [u for u in light_verts if u != x0]
    fixed_set = set(fixed_sinks)
    autos: list[list[int]] = []

    for perm_h in itertools.permutations(h_other):
        pa = dict(zip(h_other, perm_h))
        for perm_n in itertools.permutations(n_other):
            p = dict(pa)
            p.update(zip(n_other, perm_n))
            p[x0] = x0
            q: dict[int, int] = {}
            ok = True
            for v, col in f.items():
                col2 = f[p[v]]
                if col in p:
                    if p[col] != col2:
                        ok = False
                        break
                else:
                    if col in fixed_set:
                        if col2 != col:
                            ok = False
                            break
                    elif col2 in fixed_set or (col in q and q[col] != col2):
                        ok = False
                        break
                    else:
                        q[col] = col2
            if not ok:
                continue
            free_d = [d for d in sym_sinks if d not in q]
            used_imgs = set(q.values())
            free_imgs = [d for d in sym_sinks if d not in used_imgs]
            for perm_s in itertools.permutations(free_imgs):
                m = list(range(13))
                for v, w in p.items():
                    m[v] = w
                for d, e in q.items():
                    m[d] = e
                for d, e in zip(free_d, perm_s):
                    m[d] = e
                if m != list(range(13)):
                    autos.append(m)
    return autos


def build_lex_leader_clauses(
    autos: Sequence[Sequence[int]],
    y_vars: dict[tuple[tuple[int, int], int], int],
    top_var: int,
    max_autos: int = 60,
) -> tuple[list[list[int]], int]:
    """Build lex-leader clauses Y <=_lex m^*(Y) (0 < 1) for up to max_autos symmetries."""
    clauses: list[list[int]] = []
    order = [y_vars[(e, c)] for e in W_EDGES for c in ALL_COLS if (e, c) in y_vars]
    inv = {var: ec for ec, var in y_vars.items()}
    cur_top = top_var

    for m in autos[:max_autos]:
        xs: list[int] = []
        zs: list[int] = []
        for var in order:
            (a, b), c = inv[var]
            a2, b2 = m[a], m[b]
            e2 = (a2, b2) if a2 < b2 else (b2, a2)
            w = y_vars[(e2, m[c])]
            if w != var:
                xs.append(var)
                zs.append(w)
        e_prev: int | None = None
        for idx, (x, z) in enumerate(zip(xs, zs)):
            if e_prev is None:
                clauses.append([-x, z])
            else:
                clauses.append([-e_prev, -x, z])
            if idx == len(xs) - 1:
                break
            cur_top += 1
            e_next = cur_top
            if e_prev is None:
                clauses.append([x, z, e_next])
                clauses.append([-x, -z, e_next])
            else:
                clauses.append([-e_prev, x, z, e_next])
                clauses.append([-e_prev, -x, -z, e_next])
            e_prev = e_next

    return clauses, cur_top


@dataclass(frozen=True)
class A13BaseEncoding:
    k: int
    clauses: list[list[int]]
    num_vars: int
    num_y_vars: int
    y_vars: dict[tuple[tuple[int, int], int], int]
    bad_vars: dict[tuple[int, int, int], int]
    cov_vars: dict[tuple[int, int], int]
    heavy_verts: tuple[int, ...]
    light_verts: tuple[int, ...]


def build_a13_base(
    k: int,
    exact_bad: bool = True,
    use_bad_cardinality: bool = True,
) -> A13BaseEncoding:
    """Build the un-symmetry-broken base CNF for A13(k), k in {0, 1}."""
    if k not in (0, 1):
        raise ValueError(f"k must be 0 or 1, got {k}")
    heavy = tuple(range(6)) if k == 0 else tuple(range(5))
    light = tuple(u for u in W_VERTS if u not in heavy)
    size: dict[int, int] = {u: (3 if u in heavy else 2) for u in W_VERTS}
    for d in D_COLS:
        size[d] = 3
    if k == 1:
        size[9] = 4

    clauses: list[list[int]] = []
    nv = 0

    def new_var() -> int:
        nonlocal nv
        nv += 1
        return nv

    y_vars: dict[tuple[tuple[int, int], int], int] = {}
    for e in W_EDGES:
        for c in ALL_COLS:
            if c not in e:
                y_vars[(e, c)] = new_var()
    num_y = nv

    def get_y(a: int, b: int, c: int) -> int:
        e = (a, b) if a < b else (b, a)
        return y_vars[(e, c)]

    # Each edge of K_9 gets exactly one non-endpoint colour.
    for e in W_EDGES:
        lits = [y_vars[(e, c)] for c in ALL_COLS if (e, c) in y_vars]
        clauses.append(lits)
        for l1, l2 in itertools.combinations(lits, 2):
            clauses.append([-l1, -l2])

    # Each colour class is a matching on W\{c} of exact size s_k(c).
    for c in ALL_COLS:
        for v in W_VERTS:
            if v == c:
                continue
            inc = [get_y(v, w, c) for w in W_VERTS if w not in (v, c)]
            for l1, l2 in itertools.combinations(inc, 2):
                clauses.append([-l1, -l2])
        edge_lits = [y_vars[(e, c)] for e in W_EDGES if (e, c) in y_vars]
        enc = CardEnc.equals(edge_lits, bound=size[c], top_id=nv, encoding=EncType.seqcounter)
        nv = max(nv, enc.nv)
        clauses.extend(enc.clauses)

    # Vertex coverage indicators: cov[v, c] <-> OR_w y[{v,w}, c].
    cov_vars: dict[tuple[int, int], int] = {}
    for c in ALL_COLS:
        for v in W_VERTS:
            if v == c:
                continue
            z = new_var()
            cov_vars[(v, c)] = z
            inc = [get_y(v, w, c) for w in W_VERTS if w not in (v, c)]
            clauses.append([-z, *inc])
            for lit in inc:
                clauses.append([z, -lit])

    def unc_all_indicator(tau: tuple[int, int, int], c: int) -> int:
        a_var = new_var()
        others = [v for v in tau if v != c]
        for v in others:
            clauses.append([-a_var, -cov_vars[(v, c)]])
        if exact_bad:
            clauses.append([a_var, *[cov_vars[(v, c)] for v in others]])
        return a_var

    # Bad-triple indicators bad[tau] (Types I-IV of Lemma 4.2).
    bad_vars: dict[tuple[int, int, int], int] = {}
    d_std = D_COLS if k == 0 else D_COLS[1:]
    for tau in W_TRIPLES:
        opts: list[int] = []
        a, b, c = tau
        for p, q, r in ((a, b, c), (a, c, b), (b, c, a)):
            opts.append(get_y(p, q, r))
        for d in d_std:
            opts.append(unc_all_indicator(tau, d))
        for u in heavy:
            if u in tau:
                opts.append(unc_all_indicator(tau, u))
        if k == 1:
            for p, q, r in ((a, b, c), (a, c, b), (b, c, a)):
                g = new_var()
                clauses.append([-g, get_y(p, q, 9)])
                clauses.append([-g, -cov_vars[(r, 9)]])
                if exact_bad:
                    clauses.append([g, -get_y(p, q, 9), cov_vars[(r, 9)]])
                opts.append(g)
        bt = new_var()
        bad_vars[tau] = bt
        clauses.append([-bt, *opts])
        if exact_bad:
            for opt in opts:
                clauses.append([bt, -opt])

    # Every 3-partition {A, B, C} of W must hit B.
    for A, B, C in splits_of_nine(W_VERTS):
        clauses.append([bad_vars[A], bad_vars[B], bad_vars[C]])

    # Upper bound |B| <= 34 + k (Lemma 4.2).
    if use_bad_cardinality:
        bound = 34 if k == 0 else 35
        enc = CardEnc.atmost(
            [bad_vars[t] for t in W_TRIPLES],
            bound=bound,
            top_id=nv,
            encoding=EncType.seqcounter,
        )
        nv = max(nv, enc.nv)
        clauses.extend(enc.clauses)

    return A13BaseEncoding(
        k=k,
        clauses=clauses,
        num_vars=nv,
        num_y_vars=num_y,
        y_vars=y_vars,
        bad_vars=bad_vars,
        cov_vars=cov_vars,
        heavy_verts=heavy,
        light_verts=light,
    )


@dataclass(frozen=True)
class CubeFamilySpec:
    family: str  # 'k0_N', 'k1_Hw', 'k1_Nw'
    k: int
    x0: int
    w_star_uncovered: bool
    sym_sinks: tuple[int, ...]
    fixed_sinks: tuple[int, ...]
    orbits: tuple[StarOrbit, ...]


def get_cube_family(family: str) -> CubeFamilySpec:
    """Return the canonical star-cube family specification ('k0_N', 'k1_Hw', or 'k1_Nw')."""
    if family == "k0_N":
        orbits = enumerate_star_orbits({"H": 6, "N": 2}, ("H", "N"), num_interchangeable_sinks=4)
        return CubeFamilySpec("k0_N", 0, 6, False, (9, 10, 11, 12), (), tuple(orbits))
    if family == "k1_Hw":
        orbits = enumerate_star_orbits({"H": 4, "N": 4}, ("H", "N"), num_interchangeable_sinks=3)
        return CubeFamilySpec("k1_Hw", 1, 0, True, (10, 11, 12), (9,), tuple(orbits))
    if family == "k1_Nw":
        orbits = enumerate_star_orbits({"H": 5, "N": 3}, ("H", "N"), num_interchangeable_sinks=3)
        return CubeFamilySpec("k1_Nw", 1, 5, True, (10, 11, 12), (9,), tuple(orbits))
    raise ValueError(f"Unknown cube family {family!r}; expected 'k0_N', 'k1_Hw', or 'k1_Nw'")


def build_cube_clauses(
    base: A13BaseEncoding,
    spec: CubeFamilySpec,
    cube_index: int,
    max_autos: int = 60,
) -> tuple[list[list[int]], int, int]:
    """Build the extra (unit + residual lex-leader) clauses for a single cube.

    Returns ``(extra_clauses, total_num_vars, stabilizer_order)``.
    """
    orbit = spec.orbits[cube_index]
    verts_by_type = {
        "H": [u for u in base.heavy_verts if u != spec.x0],
        "N": [u for u in base.light_verts if u != spec.x0],
    }
    f = realise_star_orbit(orbit, verts_by_type, spec.sym_sinks, special_sink=None)
    units: list[list[int]] = []
    for v, col in f.items():
        e = (spec.x0, v) if spec.x0 < v else (v, spec.x0)
        units.append([base.y_vars[(e, col)]])
    if spec.w_star_uncovered:
        units.append([-base.cov_vars[(spec.x0, 9)]])

    autos = stabilizer_automorphisms(
        spec.x0,
        f,
        base.heavy_verts,
        base.light_verts,
        spec.sym_sinks,
        spec.fixed_sinks,
    )
    stab_order = len(autos) + 1
    rng = random.Random(cube_index)
    autos_shuffled = list(autos)
    rng.shuffle(autos_shuffled)
    lex_cl, total_nv = build_lex_leader_clauses(
        autos_shuffled,
        base.y_vars,
        base.num_vars,
        max_autos=max_autos,
    )
    return units + lex_cl, total_nv, stab_order
