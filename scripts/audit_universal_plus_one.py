"""Verification script for Theorem 1.2 (universal b(n)+1 upper bound).

Checks the simultaneous bridge lemma, merge-potential bound, exact rational
expectation on odd 7 <= n <= 199, rational tail envelope U_tail(201) < 2,
and exhaustive partition means on small orders from first principles.
"""

from __future__ import annotations

import random
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, product
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from wild_numbers.factorizations import (  # noqa: E402
    cycle_switched_colouring,
    k8_nonisomorphic_colourings,
    latin_1factorization,
    puncture_even_colouring,
    twisted_doubled_colouring,
)
from wild_numbers.round_robin import round_robin_colouring, validate_colouring  # noqa: E402


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def q_closed(n: int, u: int) -> Fraction:
    """Probability that a uniform u-subset is closed under one near-1-factor."""
    require(n >= 3 and n % 2 == 1, f"q_closed expects odd n >= 3, got {n}")
    require(0 <= u <= n, f"invalid subset size u={u} for n={n}")
    h = (n - 1) // 2
    return Fraction(comb(h, u // 2), comb(n, u))


def q_double_factorial(n: int, u: int) -> Fraction:
    """Independent product form for q, derived by cancellation of binomial factors."""
    require(n % 2 == 1 and 1 <= u <= n - 1, f"invalid (n,u)=({n},{u})")
    k = (u + 1) // 2
    numerator = 1
    for odd in range(1, 2 * k, 2):
        numerator *= odd
    denominator = 1
    for j in range(k):
        denominator *= n - 2 * j
    return Fraction(numerator, denominator)


def allowed_profiles(n: int) -> list[tuple[int, ...]]:
    """Return all permitted 3/4/5 profiles for odd n >= 7."""
    require(n >= 7 and n % 2 == 1, f"profiles require odd n >= 7, got {n}")
    r, rem = divmod(n, 3)
    if rem == 0:
        return [(3,) * r]
    if rem == 1:
        return [tuple(sorted((4,) + (3,) * (r - 1), reverse=True))]
    return [
        tuple(sorted((4, 4) + (3,) * (r - 2), reverse=True)),
        tuple(sorted((5,) + (3,) * (r - 1), reverse=True)),
    ]


def expectation_bad_cuts(n: int, profile: tuple[int, ...]) -> Fraction:
    """Exact E[t] by counting selected component subsets and closed vertex sets."""
    require(bool(profile), "profile must contain at least one part")
    require(sum(profile) == n, f"profile sums to {sum(profile)}, expected {n}")
    counts = Counter(profile)
    sizes = tuple(sorted(counts))
    r = len(profile)
    total = Fraction(0)
    ranges = [range(counts[size] + 1) for size in sizes]
    for selected_counts in product(*ranges):
        selected_parts = sum(selected_counts)
        if selected_parts == 0 or selected_parts == r:
            continue
        u = sum(size * count for size, count in zip(sizes, selected_counts))
        ways = 1
        for size, count in zip(sizes, selected_counts):
            ways *= comb(counts[size], count)
        total += ways * q_closed(n, u)
    return n * total


def best_profile(n: int) -> tuple[tuple[int, ...], Fraction]:
    candidates = [(p, expectation_bad_cuts(n, p)) for p in allowed_profiles(n)]
    return min(candidates, key=lambda pair: pair[1])


def profile_partition_count(n: int, profile: tuple[int, ...]) -> int:
    counts = Counter(profile)
    answer = factorial(n)
    for size, multiplicity in counts.items():
        answer //= factorial(size) ** multiplicity
        answer //= factorial(multiplicity)
    return answer


def profile_partitions(n: int, profile: tuple[int, ...]):
    """Enumerate each unlabelled partition of the vertices with this profile once."""
    counts = Counter(profile)

    def rec(remaining: tuple[int, ...], parts: tuple[tuple[int, ...], ...]):
        if not remaining:
            yield parts
            return
        first = remaining[0]
        for size in sorted((s for s, m in counts.items() if m), reverse=True):
            if size > len(remaining):
                continue
            for tail in combinations(remaining[1:], size - 1):
                block = (first,) + tail
                block_set = set(block)
                counts[size] -= 1
                nxt = tuple(v for v in remaining if v not in block_set)
                yield from rec(nxt, parts + (block,))
                counts[size] += 1

    yield from rec(tuple(range(n)), ())


def component_count(vertex_count: int, edges) -> int:
    """Connected-component count of an undirected multigraph; loops are harmless."""
    adjacency = [[] for _ in range(vertex_count)]
    for u, v in edges:
        require(0 <= u < vertex_count and 0 <= v < vertex_count, "edge endpoint out of range")
        if u != v:
            adjacency[u].append(v)
            adjacency[v].append(u)
    seen = [False] * vertex_count
    count = 0
    for start in range(vertex_count):
        if seen[start]:
            continue
        count += 1
        todo = [start]
        seen[start] = True
        while todo:
            u = todo.pop()
            for v in adjacency[u]:
                if not seen[v]:
                    seen[v] = True
                    todo.append(v)
    return count


def contracted_component_count(vertex_count: int, edges, u: int, v: int) -> int:
    """Count components after identifying two distinct vertices, retaining loops."""
    require(u != v, "this operation is for two distinct vertices")
    image = [x if x < max(u, v) else x - 1 for x in range(vertex_count)]
    image[max(u, v)] = min(u, v)
    new_edges = [(image[a], image[b]) for a, b in edges]
    return component_count(vertex_count - 1, new_edges)


def check_contraction_lemma() -> None:
    """Exhaust small loop/parallel-edge multigraphs and check the exact 0/-1 change."""
    checked = 0
    for n in (2, 3):
        edge_types = [(v, v) for v in range(n)] + list(combinations(range(n), 2))
        # Multiplicity 0, 1, or 2 for every possible loop/non-loop type.
        for multiplicities in product(range(3), repeat=len(edge_types)):
            edges = tuple(
                edge
                for edge, multiplicity in zip(edge_types, multiplicities)
                for _ in range(multiplicity)
            )
            old = component_count(n, edges)
            for u, v in combinations(range(n), 2):
                new = contracted_component_count(n, edges, u, v)
                require(new in (old, old - 1), (n, edges, u, v, old, new))
                checked += 1
    print(f"Contraction with loops/parallel edges: {checked} exhaustive cases; delta is 0 or -1.")


def bridge_pair(r: int, a: frozenset[int], b: frozenset[int]) -> tuple[int, int]:
    """Four-cell construction for two proper component cuts on a common set R."""
    universe = frozenset(range(r))
    aa, bb = universe - a, universe - b
    require(a and aa and b and bb, f"cuts must be nonempty and proper: r={r}, a={a}, b={b}")
    x00, x11 = a & b, aa & bb
    if x00 and x11:
        return min(x00), min(x11)
    x01, x10 = a & bb, aa & b
    require(x01 and x10, f"Venn cells failed for r={r}, a={a}, b={b}")
    return min(x01), min(x10)


def check_bridge_lemma() -> None:
    cases = 0
    for r in range(2, 8):
        proper = [
            frozenset(s)
            for k in range(1, r)
            for s in combinations(range(r), k)
        ]
        for a in proper:
            for b in proper:
                u, v = bridge_pair(r, a, b)
                require(u != v and ((u in a) != (v in a)) and ((u in b) != (v in b)),
                        (r, a, b, u, v))
                cases += 1
    print(f"Two-cut Venn bridge: {cases} exhaustive cut pairs on |R|=2..7 passed.")


def phi(delta: tuple[int, ...] | list[int]) -> int:
    return max(max(delta, default=0), (sum(delta) + 1) // 2)


def integer_partitions(total: int, maximum: int | None = None):
    """Nonincreasing integer vectors, one representative for each coordinate multiset."""
    if total == 0:
        yield ()
        return
    if maximum is None:
        maximum = total
    for value in range(min(total, maximum), 0, -1):
        for tail in integer_partitions(total - value, value):
            yield (value,) + tail


def check_potential_and_quarter_cut() -> None:
    checked = 0
    for total in range(15):
        for delta in integer_partitions(total):
            b_value = sum((1 << d) - 1 for d in delta)
            require(phi(delta) <= (b_value + 1) // 2,
                    f"quarter-cut failed: delta={delta}, Phi={phi(delta)}, B={b_value}")
            if b_value == 0:
                require(not any(delta), f"B=0 with nonzero delta: {delta}")
            if b_value in (1, 2):
                require(phi(delta) <= 1, f"B={b_value} but Phi={phi(delta)} for {delta}")
            positive = [i for i, d in enumerate(delta) if d > 0]
            if len(positive) >= 2:
                top = tuple(sorted((delta[i] for i in positive), reverse=True)[:2])
                top_pairs = [
                    (i, j)
                    for i, j in combinations(positive, 2)
                    if tuple(sorted((delta[i], delta[j]), reverse=True)) == top
                ]
                for i, j in top_pairs:
                    # Exhaust every possible collateral decrement outside the selected pair.
                    collateral = [x for x in positive if x not in (i, j)]
                    for bits in product((0, 1), repeat=len(collateral)):
                        nxt = list(delta)
                        nxt[i] -= 1
                        nxt[j] -= 1
                        for k, take in zip(collateral, bits):
                            nxt[k] -= take
                        require(phi(nxt) <= phi(delta) - 1,
                                f"top-two potential failed: {delta}, pair={(i,j)}, collateral={bits}, next={nxt}")
            checked += 1
    require(phi(()) == 0, "empty vector potential is not zero")

    # Counterexample showing that merging two non-maximal excesses need not decrease Phi:
    defect, non_top = (5, 1, 1), (5, 0, 0)
    require(phi(defect) == 5 and phi(non_top) == 5, "unexpected Phi values on (5,1,1)/(5,0,0)")
    print(f"Potential/quarter-cut: {checked} integer partitions through sum 14 passed.")


def f_triple(n: int) -> Fraction:
    r = n // 3
    return sum(
        (n * comb(r, s) * q_closed(n, 3 * s) for s in range(1, (n - 1) // 6 + 1)),
        Fraction(0),
    )


def u_tail(n: int) -> Fraction:
    require(n >= 25 and n % 2 == 1, f"tail envelope expects odd n >=25, got {n}")
    return (
        Fraction(n, n - 2)
        + Fraction(5, 6) * Fraction(n, n - 2) * Fraction(n - 3, n - 4)
        + Fraction(35, 6 * (n - 2))
        * Fraction(n, n - 4)
        * Fraction(n, n - 6)
        * Fraction(n, n - 8)
        * (Fraction(2) + Fraction(13 * n, 6 * (n - 14)))
    )


def validate_matching_probabilities() -> None:
    pairs = 0
    for n in range(7, 302, 2):
        h = (n - 1) // 2
        values = [q_closed(n, u) for u in range(1, h + 2)]
        require(all(a >= b for a, b in pairwise(values)),
                f"q is not monotone on 1..(n+1)/2 for n={n}: {values}")
        for k in range(1, h + 1):
            for u in (2 * k - 1, 2 * k):
                require(q_closed(n, u) == q_double_factorial(n, u),
                        f"double-factorial mismatch n={n}, u={u}")
                pairs += 1
            require(q_closed(n, 2 * k - 1) == q_closed(n, 2 * k),
                    f"parity pair mismatch n={n}, k={k}")
        require(q_closed(n, n - 1) == Fraction(1, n),
                f"largest identity endpoint wrong n={n}: q={q_closed(n,n-1)}")
    print(f"Matching probabilities: exact identities, paired values, endpoints, and monotonicity passed ({pairs} identity cases).")


def validate_profiles_and_tail() -> tuple[list[tuple[int, Fraction]], Fraction]:
    profile_results: list[tuple[int, Fraction]] = []
    for n in range(7, 200, 2):
        prof, expected = best_profile(n)
        half = expected / 2
        profile_results.append((n, half))
        require(half <= f_triple(n), f"E*/2 <= F failed at n={n}: {half} > {f_triple(n)}")
    maximum_n, maximum = max(profile_results, key=lambda pair: pair[1])
    require(q_closed(7, 3) == Fraction(3, 35), "q(7,3) definition check")
    e7 = best_profile(7)[1] / 2
    e11 = best_profile(11)[1] / 2
    require(e7 == Fraction(3, 5), f"E*(7)/2={e7}, expected 3/5")
    require(e11 == Fraction(19, 21), f"E*(11)/2={e11}, expected 19/21")
    require(maximum < 3, f"finite maximum is not <3: n={maximum_n}, value={maximum}")
    require(maximum_n == 27, f"maximum occurred at n={maximum_n}, expected 27")
    for n in range(13, 1002, 2):
        require(best_profile(n)[1] / 2 >= 1,
                f"claimed floor(E*/2)>=1 failed at odd n={n}: {best_profile(n)[1] / 2}")

    # The named boundary orders stop at s_max=4; no s=5 term is used in this bound.
    for n in (25, 27, 29):
        s_max = (n - 1) // 6
        require(s_max == 4, f"boundary s_max changed: n={n}, s_max={s_max}")
        a = [n * comb(n // 3, s) * q_closed(n, 3 * s) for s in range(1, s_max + 1)]
        require(a[3] < a[2], f"boundary a4<a3 failed at n={n}: {a}")
        require(sum(a, Fraction(0)) == f_triple(n), f"boundary F expansion mismatch at n={n}")
        require(f_triple(n) <= u_tail(n), f"boundary tail envelope failed at n={n}")

    for n in range(25, 502, 2):
        terms = [
            n * comb(n // 3, s) * q_closed(n, 3 * s)
            for s in range(1, (n - 1) // 6 + 1)
        ]
        require(f_triple(n) <= u_tail(n), f"F<=U_tail failed at n={n}")
        for s in range(3, len(terms)):
            require(terms[s] < terms[s - 1],
                    f"a_(s+1)<a_s failed at n={n}, s={s+1}: {terms[s]} >= {terms[s-1]}")
        if n >= 113:
            require(best_profile(n)[1] / 2 < 2, f"E*/2 >=2 at n={n}")

    u201 = u_tail(201)
    expected_u201 = Fraction(146780415021, 73573524596)
    require(u201 == expected_u201, f"U_tail(201) mismatch: {u201}")
    require(f_triple(201) <= u201 < 2, f"F(201) <= U_tail(201) < 2 failed: F={f_triple(201)}, U={u201}")

    print(
        f"Exact mixed expectation: max E*/2 on odd 7..199 is {maximum} "
        f"({float(maximum):.9f}) at n={maximum_n}; E*(7)/2={e7}, E*(11)/2={e11}."
    )
    print(f"Tail envelope: F(201)={float(f_triple(201)):.9f} <= U(201)={u201} ({float(u201):.9f}) < 2; boundary n=25,27,29 passed.")
    return profile_results, maximum


def owner_map(parts: tuple[tuple[int, ...], ...], n: int) -> list[int]:
    owner = [-1] * n
    for i, part in enumerate(parts):
        for v in part:
            require(owner[v] == -1, f"vertex {v} appears in two parts")
            owner[v] = i
    require(all(x >= 0 for x in owner), "partition omits a vertex")
    return owner


def bad_cut_pair_count(matchings, parts: tuple[tuple[int, ...], ...], n: int) -> int:
    """Compute B(P)=sum_i(2^(kappa_i-1)-1) using independent graph traversal."""
    owners = owner_map(parts, n)
    total = 0
    for matching in matchings:
        quotient_edges = [(owners[u], owners[v]) for u, v in matching if owners[u] != owners[v]]
        kappa = component_count(len(parts), quotient_edges)
        total += (1 << (kappa - 1)) - 1
    return total


def small_test_colourings() -> dict[int, list[tuple[str, tuple[tuple[tuple[int, int], ...], ...]]]]:
    result = {}

    f8 = k8_nonisomorphic_colourings()[0][1]
    f10 = cycle_switched_colouring(10, round_robin_colouring(10))
    f12 = latin_1factorization(12, 0)
    f14 = twisted_doubled_colouring(7)
    result[7] = [
        ("rho", tuple(tuple(m) for m in round_robin_colouring(7))),
        ("punctured_K8_factorization", tuple(tuple(m) for m in puncture_even_colouring(8, f8, removed_vertex=7))),
    ]
    result[9] = [
        ("rho", tuple(tuple(m) for m in round_robin_colouring(9))),
        ("punctured_switched_K10", tuple(tuple(m) for m in puncture_even_colouring(10, f10, removed_vertex=9))),
    ]
    result[11] = [
        ("rho", tuple(tuple(m) for m in round_robin_colouring(11))),
        ("punctured_latin_K12", tuple(tuple(m) for m in puncture_even_colouring(12, f12, removed_vertex=11))),
    ]
    result[13] = [
        ("rho", tuple(tuple(m) for m in round_robin_colouring(13))),
        ("punctured_twisted_K14", tuple(tuple(m) for m in puncture_even_colouring(14, f14, removed_vertex=13))),
    ]
    for n, colourings in result.items():
        for name, mats in colourings:
            validate_colouring(n, mats)
            require(len(mats) == n, f"{name}: expected {n} near-1-factors")
    return result


def check_exhaustive_profile_means() -> None:
    colourings = small_test_colourings()
    total_partitions = 0
    for n in (7, 9, 11, 13):
        profiles = allowed_profiles(n)
        for profile in profiles:
            theoretical = expectation_bad_cuts(n, profile) / 2
            parts_iter = profile_partitions(n, profile)
            count = 0
            sums = {name: 0 for name, _ in colourings[n]}
            for parts in parts_iter:
                count += 1
                for name, mats in colourings[n]:
                    sums[name] += bad_cut_pair_count(mats, parts, n)
            expected_count = profile_partition_count(n, profile)
            require(count == expected_count,
                    f"partition enumeration mismatch n={n}, profile={profile}: {count} != {expected_count}")
            for name, total in sums.items():
                actual = Fraction(total, count)
                require(actual == theoretical,
                        f"exact mean mismatch n={n}, profile={profile}, colouring={name}: "
                        f"actual={actual}, formula={theoretical}, sum={total}, count={count}")
            total_partitions += count * len(colourings[n])
            print(
                f"  n={n}, profile={profile}: {count} partitions x {len(colourings[n])} "
                f"colourings; exact mean B={theoretical}."
            )
    print(f"Exhaustive partition means passed across {total_partitions} partition-colouring cases.")


def random_partition(n: int, profile: tuple[int, ...], rng: random.Random) -> tuple[tuple[int, ...], ...]:
    vertices = list(range(n))
    rng.shuffle(vertices)
    parts = []
    offset = 0
    for size in profile:
        parts.append(tuple(vertices[offset : offset + size]))
        offset += size
    require(offset == n, f"random profile did not cover n={n}")
    return tuple(parts)


def check_seeded_larger_profiles() -> None:
    rng = random.Random(20261205)
    for n in (15, 17, 21, 27):
        profile, expected = best_profile(n)
        matchings = tuple(tuple(m) for m in round_robin_colouring(n))
        samples = 250
        sum_b = 0
        for _ in range(samples):
            parts = random_partition(n, profile, rng)
            b_value = bad_cut_pair_count(matchings, parts, n)
            deltas = []
            owners = owner_map(parts, n)
            for matching in matchings:
                edges = [(owners[u], owners[v]) for u, v in matching if owners[u] != owners[v]]
                deltas.append(component_count(len(parts), edges) - 1)
            require(phi(deltas) <= (b_value + 1) // 2,
                    f"random quotient inequality failed n={n}, parts={parts}, delta={deltas}, B={b_value}")
            sum_b += b_value
        empirical = Fraction(sum_b, samples)
        print(
            f"  seeded n={n}, seed=20261205, samples={samples}: "
            f"mean B={empirical} (exact expectation {expected / 2})."
        )
    print("Seeded larger-profile quotient checks passed.")


def main() -> int:
    started = time.perf_counter()
    print("Theorem 1.2 audit (universal b(n)+1 upper bound)")
    check_contraction_lemma()
    check_bridge_lemma()
    check_potential_and_quarter_cut()
    validate_matching_probabilities()
    validate_profiles_and_tail()
    check_exhaustive_profile_means()
    check_seeded_larger_profiles()
    print(f"All Theorem 1.2 audit checks passed in {time.perf_counter() - started:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
