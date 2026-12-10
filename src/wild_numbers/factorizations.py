"""Non-round-robin 1-factorizations of K_n (n <= 14), puncturing, and 2-colour cycle fingerprints."""

from __future__ import annotations

from collections import Counter
from collections.abc import Sequence
from functools import lru_cache
from itertools import permutations

from .round_robin import Edge, Matching, normalize_edge, round_robin_colouring, validate_colouring

_SUPPORTED_EVEN_ORDERS = frozenset({12, 14})


def colouring_cycle_fingerprint(
    n: int, matchings: Sequence[Sequence[Edge]]
) -> tuple[tuple[tuple[int, ...], int], ...]:
    """Return sorted multiset of 2-factor cycle-length partitions across all colour pairs (i < j).

    For even n, each union M_i U M_j is 2-regular and decomposes into even cycles; this tuple
    is a strict isomorphism invariant under arbitrary vertex relabelings and colour permutations.
    """
    validate_colouring(n, matchings)
    if n % 2 != 0:
        raise ValueError(f"Cycle fingerprint requires even n (1-factorization), got {n}")

    counts: Counter[tuple[int, ...]] = Counter()
    num_colours = len(matchings)
    for i in range(num_colours):
        for j in range(i + 1, num_colours):
            adj: list[list[int]] = [[] for _ in range(n)]
            for u, v in matchings[i]:
                adj[u].append(v)
                adj[v].append(u)
            for u, v in matchings[j]:
                adj[u].append(v)
                adj[v].append(u)

            visited = [False] * n
            cycle_lengths: list[int] = []
            for start in range(n):
                if visited[start]:
                    continue
                cur = start
                length = 0
                while not visited[cur]:
                    visited[cur] = True
                    length += 1
                    n0, n1 = adj[cur][0], adj[cur][1]
                    if not visited[n0]:
                        cur = n0
                    elif not visited[n1]:
                        cur = n1
                    else:
                        break
                cycle_lengths.append(length)
            counts[tuple(sorted(cycle_lengths))] += 1

    return tuple(sorted(counts.items()))


def _switch_pair_first_cycle(
    n: int, matchings: Sequence[Sequence[Edge]], i: int, j: int
) -> list[Matching] | None:
    set_i = {normalize_edge(u, v) for u, v in matchings[i]}
    set_j = {normalize_edge(u, v) for u, v in matchings[j]}
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in set_i | set_j:
        adj[u].append(v)
        adj[v].append(u)

    visited = [False] * n
    cur = 0
    cycle_verts: list[int] = []
    while not visited[cur]:
        visited[cur] = True
        cycle_verts.append(cur)
        n0, n1 = adj[cur][0], adj[cur][1]
        if not visited[n0]:
            cur = n0
        elif not visited[n1]:
            cur = n1
        else:
            break

    if len(cycle_verts) == n:
        return None

    cycle_edges = {
        normalize_edge(cycle_verts[idx], cycle_verts[(idx + 1) % len(cycle_verts)])
        for idx in range(len(cycle_verts))
    }
    out = [[normalize_edge(u, v) for u, v in m] for m in matchings]
    out[i] = sorted((set_i - cycle_edges) | (set_j & cycle_edges))
    out[j] = sorted((set_j - cycle_edges) | (set_i & cycle_edges))
    validate_colouring(n, out)
    return out


def cycle_switched_colouring(n: int, matchings: Sequence[Sequence[Edge]]) -> list[Matching]:
    """Swap colours along the first proper alternating cycle in M_i U M_j (i < j)."""
    validate_colouring(n, matchings)
    if n % 2 != 0:
        raise ValueError(f"Cycle switching requires even n (1-factorization), got {n}")

    num_colours = len(matchings)
    for i in range(num_colours):
        for j in range(i + 1, num_colours):
            switched = _switch_pair_first_cycle(n, matchings, i, j)
            if switched is not None:
                return switched

    raise ValueError(f"Colouring of K_{n} is a perfect 1-factorization (no proper 2-colour cycle to switch)")


def twisted_doubled_colouring(odd_m: int) -> list[Matching]:
    """Construct a deterministic non-round-robin 1-factorization of K_{2 * odd_m} (odd_m >= 5).

    Splits V = A U B (|A| = |B| = odd_m), pairs round c of rho_{odd_m} on A with twisted round
    pi(c) on B (transposing rounds 1 <-> 2), joins their bye vertices (c, odd_m + pi(c)), and
    decomposes the residual (odd_m - 1)-regular bipartite graph into perfect matchings via Konig.
    """
    if odd_m < 5 or odd_m % 2 == 0:
        raise ValueError(f"odd_m must be an odd integer >= 5, got {odd_m}")

    n = 2 * odd_m
    rho_m = round_robin_colouring(odd_m)
    col_perm = list(range(odd_m))
    col_perm[1], col_perm[2] = col_perm[2], col_perm[1]

    matchings: list[Matching] = []
    used_bip: set[tuple[int, int]] = set()

    for c in range(odd_m):
        cb = col_perm[c]
        m: Matching = list(rho_m[c])
        m.extend(normalize_edge(odd_m + u, odd_m + v) for u, v in rho_m[cb])
        m.append(normalize_edge(c, odd_m + cb))
        m.sort()
        matchings.append(m)
        used_bip.add((c, cb))

    avail: set[tuple[int, int]] = {
        (x, y) for x in range(odd_m) for y in range(odd_m) if (x, y) not in used_bip
    }

    for _ in range(odd_m - 1):
        adj = {x: sorted(y for (xx, y) in avail if xx == x) for x in range(odd_m)}
        match_y: dict[int, int] = {}

        def _augment(u: int, seen: set[int]) -> bool:
            for y in adj[u]:
                if y in seen:
                    continue
                seen.add(y)
                if y not in match_y or _augment(match_y[y], seen):
                    match_y[y] = u
                    return True
            return False

        for x in range(odd_m):
            if not _augment(x, set()):
                raise RuntimeError("Failed to find perfect matching in regular bipartite residual")

        bip_m: Matching = []
        for y, x in match_y.items():
            avail.remove((x, y))
            bip_m.append(normalize_edge(x, odd_m + y))
        bip_m.sort()
        matchings.append(bip_m)

    validate_colouring(n, matchings)
    return matchings


def puncture_even_colouring(
    even_n: int,
    matchings: Sequence[Sequence[Edge]],
    *,
    removed_vertex: int | None = None,
) -> list[Matching]:
    """Delete one vertex from any 1-factorization of even K_{2m} to get a near-1-factorization of K_{2m-1}."""
    validate_colouring(even_n, matchings)
    if even_n < 4 or even_n % 2 != 0:
        raise ValueError(f"puncture_even_colouring requires even_n >= 4, got {even_n}")

    v_rem = (even_n - 1) if removed_vertex is None else removed_vertex
    if not (0 <= v_rem < even_n):
        raise ValueError(f"removed_vertex {v_rem} out of range for K_{even_n}")

    def _relabel(v: int) -> int:
        return v if v < v_rem else v - 1

    out: list[Matching] = []
    for m in matchings:
        m_odd: Matching = []
        for u, v in m:
            if u == v_rem or v == v_rem:
                continue
            m_odd.append(normalize_edge(_relabel(u), _relabel(v)))
        m_odd.sort()
        out.append(m_odd)

    validate_colouring(even_n - 1, out)
    return out


def _are_factorizations_isomorphic_k8(
    f1: Sequence[Sequence[Edge]],
    f2: Sequence[Sequence[Edge]],
    perms_s8: Sequence[tuple[int, ...]],
) -> bool:
    target_set = frozenset(frozenset(m) for m in f2)
    for p in perms_s8:
        mapped = frozenset(
            frozenset((p[u], p[v]) if p[u] < p[v] else (p[v], p[u]) for u, v in m)
            for m in f1
        )
        if mapped == target_set:
            return True
    return False


def k8_nonisomorphic_colourings() -> list[tuple[str, list[Matching]]]:
    """Generate all 6 non-isomorphic 1-factorizations of K_8 with canonical names."""

    def _perfect_matchings(verts: list[int]) -> list[tuple[Edge, ...]]:
        if not verts:
            return [()]
        v0 = verts[0]
        out: list[tuple[Edge, ...]] = []
        for idx in range(1, len(verts)):
            v1 = verts[idx]
            rest = verts[1:idx] + verts[idx + 1 :]
            for sub in _perfect_matchings(rest):
                out.append(((v0, v1), *sub))
        return out

    all_m = [frozenset(m) for m in _perfect_matchings(list(range(8)))]
    m0 = frozenset([(0, 1), (2, 3), (4, 5), (6, 7)])
    m1_c8 = frozenset([(1, 2), (3, 4), (5, 6), (0, 7)])
    m1_c4 = frozenset([(1, 2), (0, 3), (5, 6), (4, 7)])

    def _extend(chosen: list[frozenset[Edge]], avail: list[frozenset[Edge]]) -> list[list[Matching]]:
        if len(chosen) == 7:
            return [[sorted(m) for m in chosen]]
        used = set().union(*chosen)
        target: Edge | None = None
        for u in range(8):
            for v in range(u + 1, 8):
                if (u, v) not in used:
                    target = (u, v)
                    break
            if target is not None:
                break
        assert target is not None
        found: list[list[Matching]] = []
        for m in avail:
            if target in m and not (m & used):
                next_avail = [cand for cand in avail if not (cand & m)]
                found.extend(_extend([*chosen, m], next_avail))
        return found

    candidates = _extend([m0, m1_c8], [m for m in all_m if not (m & (m0 | m1_c8))]) + _extend(
        [m0, m1_c4], [m for m in all_m if not (m & (m0 | m1_c4))]
    )

    by_fp: dict[tuple[tuple[tuple[int, ...], int], ...], list[list[Matching]]] = {}
    perms_s8: list[tuple[int, ...]] | None = None

    for cand in candidates:
        fp = colouring_cycle_fingerprint(8, cand)
        bucket = by_fp.setdefault(fp, [])
        if not bucket:
            bucket.append(cand)
        else:
            if perms_s8 is None:
                perms_s8 = list(permutations(range(8)))
            if not any(_are_factorizations_isomorphic_k8(cand, rep, perms_s8) for rep in bucket):
                bucket.append(cand)

    flat: list[tuple[int, list[Matching]]] = []
    for fp, reps in by_fp.items():
        c4_pairs = dict(fp).get((4, 4), 0)
        for rep in reps:
            flat.append((c4_pairs, rep))
    flat.sort(key=lambda item: (-item[0], item[1]))

    named: list[tuple[str, list[Matching]]] = []
    for idx, (c4_pairs, rep) in enumerate(flat, start=1):
        label = f"k8_f{idx}_c4pairs{c4_pairs}"
        validate_colouring(8, rep)
        named.append((label, rep))
    return named


def _validate_sts(v: int, blocks: Sequence[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    expected = v * (v - 1) // 6
    norm_blocks = [tuple(sorted(b)) for b in blocks]
    if len(norm_blocks) != expected:
        raise ValueError(f"STS({v}) requires {expected} blocks, got {len(norm_blocks)}")
    seen_pairs: set[Edge] = set()
    for a, b, c in norm_blocks:
        if not (0 <= a < b < c < v):
            raise ValueError(f"Invalid STS({v}) triple {(a, b, c)}")
        for p in ((a, b), (a, c), (b, c)):
            if p in seen_pairs:
                raise ValueError(f"Duplicate pair {p} in STS({v})")
            seen_pairs.add(p)
    if len(seen_pairs) != v * (v - 1) // 2:
        raise ValueError(f"Incomplete pair coverage in STS({v})")
    return sorted(norm_blocks)


def _sts_to_1factorization(v: int, blocks: Sequence[tuple[int, int, int]]) -> list[Matching]:
    """Convert an STS(v) on {0..v-1} into a Steiner 1-factorization of K_{v+1} (infinity = v)."""
    valid_blocks = _validate_sts(v, blocks)
    inf = v
    matchings: list[Matching] = [[(x, inf)] for x in range(v)]
    for a, b, c in valid_blocks:
        matchings[a].append((b, c))
        matchings[b].append((a, c))
        matchings[c].append((a, b))
    for m in matchings:
        m.sort()
    validate_colouring(v + 1, matchings)
    return matchings


def _cyclic_sts_blocks(v: int, base_blocks: Sequence[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    blocks: list[tuple[int, int, int]] = []
    for a, b, c in base_blocks:
        for s in range(v):
            t = sorted(((a + s) % v, (b + s) % v, (c + s) % v))
            blocks.append((t[0], t[1], t[2]))
    return _validate_sts(v, blocks)


def _pasch_switch_step(
    v: int, blocks: Sequence[tuple[int, int, int]]
) -> list[list[tuple[int, int, int]]]:
    """Return STS(v) block systems obtained by switching one Pasch (4- block, 6-point) configuration."""
    b_list = _validate_sts(v, blocks)
    b_set = set(b_list)
    pair_owner: dict[Edge, tuple[int, int, int]] = {}
    for t in b_list:
        a, b, c = t
        pair_owner[(a, b)] = t
        pair_owner[(a, c)] = t
        pair_owner[(b, c)] = t

    seen_pasch: set[frozenset[tuple[int, int, int]]] = set()
    out: list[list[tuple[int, int, int]]] = []

    for i, t1 in enumerate(b_list):
        s1 = set(t1)
        for j in range(i + 1, len(b_list)):
            t2 = b_list[j]
            inter = s1 & set(t2)
            if len(inter) != 1:
                continue
            a = next(iter(inter))
            b_pts = sorted(s1 - {a})
            d_pts = sorted(set(t2) - {a})
            for b, c in (b_pts, b_pts[::-1]):
                d, e = d_pts
                t3 = pair_owner[normalize_edge(b, d)]
                f_set = set(t3) - {b, d}
                if len(f_set) != 1:
                    continue
                f = next(iter(f_set))
                if f in {a, b, c, d, e}:
                    continue
                t4 = tuple(sorted((c, e, f)))
                if t4 in b_set:
                    old4 = frozenset((t1, t2, t3, t4))
                    if old4 in seen_pasch:
                        continue
                    seen_pasch.add(old4)
                    new4 = [
                        tuple(sorted((a, b, d))),
                        tuple(sorted((a, c, e))),
                        tuple(sorted((b, c, f))),
                        tuple(sorted((d, e, f))),
                    ]
                    switched = sorted((b_set - old4) | set(new4))
                    out.append(switched)
    return out


@lru_cache(maxsize=2)
def _steiner_k14_cached() -> tuple[tuple[tuple[Edge, ...], ...], ...]:
    b0 = _cyclic_sts_blocks(13, [(0, 1, 4), (0, 2, 7)])
    m0 = _sts_to_1factorization(13, b0)
    b1 = _pasch_switch_step(13, b0)[0]
    m1 = _sts_to_1factorization(13, b1)
    return tuple(tuple(tuple(e for e in m) for m in var) for var in (m0, m1))


def steiner_1factorization(n: int = 14, variant: int = 0) -> list[Matching]:
    """Construct a non-cyclic STS(13)-based Steiner 1-factorization of K_14 (cyclic STS(13) or Pasch-switched)."""
    if variant < 0:
        raise ValueError(f"variant must be >= 0, got {variant}")
    if n != 14:
        raise ValueError(f"steiner_1factorization in this package supports n = 14, got {n}")
    variants = _steiner_k14_cached()
    chosen = variants[variant % len(variants)]
    return [list(m) for m in chosen]


@lru_cache(maxsize=4)
def _latin_variants_cached(n: int) -> tuple[tuple[tuple[Edge, ...], ...], ...]:
    m = n // 2
    rho_m = round_robin_colouring(m)
    variants: list[list[Matching]] = []

    if m % 2 == 0:
        half_m = m // 2
        for swap_count in range(4):
            q = [[(x + r) % m for x in range(m)] for r in range(m)]
            for x0 in range(swap_count):
                x1 = x0 + half_m
                r0, r1 = 0, half_m
                q[r0][x0], q[r0][x1] = q[r0][x1], q[r0][x0]
                q[r1][x0], q[r1][x1] = q[r1][x1], q[r1][x0]

            matchings: list[Matching] = []
            for c in range(m - 1):
                cb = (c + swap_count) % (m - 1)
                edge_list: Matching = list(rho_m[c])
                edge_list.extend(normalize_edge(m + u, m + v) for u, v in rho_m[cb])
                edge_list.sort()
                matchings.append(edge_list)
            for r in range(m):
                edge_list = [normalize_edge(x, m + q[r][x]) for x in range(m)]
                edge_list.sort()
                matchings.append(edge_list)
            validate_colouring(n, matchings)
            variants.append(matchings)
    else:
        p0 = list(range(m))
        p0[1], p0[2] = p0[2], p0[1]
        p1 = list(range(m))
        p1[0], p1[1], p1[2] = 1, 2, 0
        p2 = list(range(m))
        p2[0], p2[1], p2[2], p2[3] = 1, 0, 3, 2
        p3 = list(range(m))
        p3[1], p3[3], p3[2], p3[4] = p3[3], p3[1], p3[4], p3[2]

        for b_perm in (p0, p1, p2, p3):
            q = [[b_perm[(x + r) % m] for x in range(m)] for r in range(m)]
            matchings = []
            for c in range(m):
                cb = q[0][c]
                edge_list = list(rho_m[c])
                edge_list.extend(normalize_edge(m + u, m + v) for u, v in rho_m[cb])
                edge_list.append(normalize_edge(c, m + cb))
                edge_list.sort()
                matchings.append(edge_list)
            for r in range(1, m):
                edge_list = [normalize_edge(c, m + q[r][c]) for c in range(m)]
                edge_list.sort()
                matchings.append(edge_list)
            validate_colouring(n, matchings)
            variants.append(matchings)

    return tuple(tuple(tuple(e for e in mm) for mm in var) for var in variants)


def latin_1factorization(n: int, variant: int = 0) -> list[Matching]:
    """Construct a Latin-square-based non-cyclic 1-factorization of K_n for n in {12, 14}."""
    if variant < 0:
        raise ValueError(f"variant must be >= 0, got {variant}")
    if n not in _SUPPORTED_EVEN_ORDERS:
        raise ValueError(
            f"latin_1factorization supports {sorted(_SUPPORTED_EVEN_ORDERS)}, got {n}"
        )
    variants = _latin_variants_cached(n)
    chosen = variants[variant % len(variants)]
    return [list(m) for m in chosen]


@lru_cache(maxsize=4)
def _non_cyclic_switched_cached(n: int) -> tuple[tuple[tuple[Edge, ...], ...], ...]:
    base = (
        twisted_doubled_colouring(n // 2)
        if (n // 2) % 2 == 1
        else latin_1factorization(n, 0)
    )
    rho_fp = colouring_cycle_fingerprint(n, round_robin_colouring(n))
    base_fp = colouring_cycle_fingerprint(n, base)
    forbidden = {rho_fp, base_fp}
    for v in range(4):
        forbidden.add(colouring_cycle_fingerprint(n, latin_1factorization(n, v)))

    variants: list[list[Matching]] = []
    num_colours = len(base)
    for i in range(num_colours):
        for j in range(i + 1, num_colours):
            cand = _switch_pair_first_cycle(n, base, i, j)
            if cand is None:
                continue
            fp = colouring_cycle_fingerprint(n, cand)
            if fp not in forbidden:
                forbidden.add(fp)
                variants.append(cand)
                if len(variants) == 4:
                    return tuple(
                        tuple(tuple(e for e in m) for m in var) for var in variants
                    )

    if not variants:
        raise RuntimeError(f"Failed to generate non-cyclic switched variant for K_{n}")
    return tuple(tuple(tuple(e for e in m) for m in var) for var in variants)


def non_cyclic_switched_1factorization(n: int, variant: int = 0) -> list[Matching]:
    """Construct a cycle-switched 1-factorization of K_n (n in {12, 14}) from a non-perfect base."""
    if variant < 0:
        raise ValueError(f"variant must be >= 0, got {variant}")
    if n not in _SUPPORTED_EVEN_ORDERS:
        raise ValueError(
            f"non_cyclic_switched_1factorization supports {sorted(_SUPPORTED_EVEN_ORDERS)}, got {n}"
        )
    variants = _non_cyclic_switched_cached(n)
    chosen = variants[variant % len(variants)]
    return [list(m) for m in chosen]
