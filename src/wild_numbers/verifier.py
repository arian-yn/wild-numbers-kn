"""Independent BFS verifier for colour-connecting edge sets W in K_n."""

from __future__ import annotations

from collections import deque
from collections.abc import Iterable, Sequence
from dataclasses import dataclass

from .round_robin import (
    Edge,
    conjectured_wild_number,
    normalize_edge,
    validate_colouring,
)


@dataclass(frozen=True)
class VerificationResult:
    n: int
    wild_size: int
    conjectured_size: int
    matches_conjecture: bool
    is_colour_connecting: bool
    is_forest: bool
    component_sizes: tuple[int, ...]
    failing_colours: tuple[int, ...]


def _canonicalize_wild_edges(
    n: int, wild_edges: Iterable[Edge], *, allow_duplicates: bool = False
) -> list[Edge]:
    if n < 3:
        raise ValueError(f"n must be at least 3, got {n}")

    canonical: list[Edge] = []
    seen: set[Edge] = set()
    for u, v in wild_edges:
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError(f"Wild edge ({u}, {v}) out of range for K_{n}")
        edge = normalize_edge(u, v)
        if edge in seen:
            if allow_duplicates:
                continue
            raise ValueError(f"Duplicate wild edge: {edge}")
        seen.add(edge)
        canonical.append(edge)
    return canonical


def _connected_components_bfs(n: int, edges: Sequence[Edge]) -> list[list[int]]:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    visited = [False] * n
    components: list[list[int]] = []
    for start in range(n):
        if visited[start]:
            continue
        comp: list[int] = []
        queue = deque([start])
        visited[start] = True
        while queue:
            cur = queue.popleft()
            comp.append(cur)
            for nxt in adj[cur]:
                if not visited[nxt]:
                    visited[nxt] = True
                    queue.append(nxt)
        components.append(comp)
    return components


def is_colour_connecting(
    n: int,
    matchings: Sequence[Sequence[Edge]],
    wild_edges: Iterable[Edge],
    *,
    check_colouring: bool = False,
    allow_duplicates: bool = False,
) -> bool:
    """Return True iff M_i union W connects all n vertices for every colour i."""
    if check_colouring:
        validate_colouring(n, matchings)
    canonical_wild = _canonicalize_wild_edges(
        n, wild_edges, allow_duplicates=allow_duplicates
    )
    for matching in matchings:
        combined = list(matching) + canonical_wild
        if len(_connected_components_bfs(n, combined)) != 1:
            return False
    return True


def verify_wild_set(
    n: int,
    matchings: Sequence[Sequence[Edge]],
    wild_edges: Iterable[Edge],
    *,
    check_colouring: bool = True,
    allow_duplicates: bool = False,
) -> VerificationResult:
    """Independently verify a candidate wild set W against colouring and connectivity criteria."""
    if check_colouring:
        validate_colouring(n, matchings)

    canonical_wild = _canonicalize_wild_edges(
        n, wild_edges, allow_duplicates=allow_duplicates
    )

    failing: list[int] = []
    for colour_idx, matching in enumerate(matchings):
        combined = list(matching) + canonical_wild
        if len(_connected_components_bfs(n, combined)) != 1:
            failing.append(colour_idx)

    wild_comps = _connected_components_bfs(n, canonical_wild)
    comp_sizes = tuple(sorted((len(c) for c in wild_comps), reverse=True))
    is_forest = len(canonical_wild) == n - len(wild_comps)
    conj = conjectured_wild_number(n)

    return VerificationResult(
        n=n,
        wild_size=len(canonical_wild),
        conjectured_size=conj,
        matches_conjecture=(len(canonical_wild) == conj),
        is_colour_connecting=(len(failing) == 0),
        is_forest=is_forest,
        component_sizes=comp_sizes,
        failing_colours=tuple(failing),
    )
