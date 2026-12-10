"""Standard round-robin minimum proper edge colourings and graph primitives for K_n."""

from __future__ import annotations

from collections.abc import Sequence
from itertools import pairwise
from typing import TypeAlias

Edge: TypeAlias = tuple[int, int]
Matching: TypeAlias = list[Edge]


def normalize_edge(u: int, v: int) -> Edge:
    """Return canonical undirected edge (min, max), rejecting self-loops."""
    if u == v:
        raise ValueError(f"Self-loop is not allowed in K_n: ({u}, {v})")
    return (u, v) if u < v else (v, u)


def conjectured_wild_number(n: int) -> int:
    """Return floor(4 * ceil(n / 2) / 3), the Dawkins et al. (2026) bound for K_n (n >= 3)."""
    if n < 3:
        raise ValueError(f"n must be at least 3, got {n}")
    ceil_half = (n + 1) // 2
    return (4 * ceil_half) // 3


def round_robin_colouring(n: int) -> list[Matching]:
    """Generate the standard round-robin minimum proper edge colouring of K_n.

    Vertices are 0..n-1.
    - For odd n: n colours, each matching has (n - 1) / 2 edges; vertex c sits out round c.
    - For even n: n - 1 colours, each matching is a perfect matching of size n / 2 formed
      by pairing round c's bye vertex c with vertex n - 1.
    """
    if n < 3:
        raise ValueError(f"n must be at least 3, got {n}")

    if n % 2 == 1:
        matchings: list[Matching] = []
        half = (n - 1) // 2
        for c in range(n):
            m = [normalize_edge((c - k) % n, (c + k) % n) for k in range(1, half + 1)]
            m.sort()
            matchings.append(m)
        return matchings

    odd_n = n - 1
    half = (odd_n - 1) // 2
    matchings = []
    for c in range(odd_n):
        m = [normalize_edge((c - k) % odd_n, (c + k) % odd_n) for k in range(1, half + 1)]
        m.append(normalize_edge(c, n - 1))
        m.sort()
        matchings.append(m)
    return matchings


def validate_colouring(n: int, matchings: Sequence[Sequence[Edge]]) -> None:
    """Verify that matchings form a minimum proper edge colouring of K_n (n >= 3)."""
    if n < 3:
        raise ValueError(f"n must be at least 3, got {n}")

    expected_colours = n if n % 2 == 1 else n - 1
    if len(matchings) != expected_colours:
        raise ValueError(
            f"Expected {expected_colours} colours for K_{n}, got {len(matchings)}"
        )

    seen_edges: set[Edge] = set()
    for colour_idx, matching in enumerate(matchings):
        used_vertices: set[int] = set()
        for u, v in matching:
            if not (0 <= u < n and 0 <= v < n):
                raise ValueError(f"Edge ({u}, {v}) out of range for K_{n}")
            edge = normalize_edge(u, v)
            if u in used_vertices or v in used_vertices:
                raise ValueError(
                    f"Colour {colour_idx} is not a proper matching: vertex repeated in {edge}"
                )
            used_vertices.add(u)
            used_vertices.add(v)
            if edge in seen_edges:
                raise ValueError(f"Edge {edge} appears in multiple colours")
            seen_edges.add(edge)

    expected_edge_count = n * (n - 1) // 2
    if len(seen_edges) != expected_edge_count:
        raise ValueError(
            f"Expected {expected_edge_count} total edges in K_{n}, got {len(seen_edges)}"
        )


def forest_from_partition(n: int, partition: Sequence[Sequence[int]]) -> list[Edge]:
    """Convert a vertex partition of 0..n-1 into a canonical path-forest edge list."""
    if n < 3:
        raise ValueError(f"n must be at least 3, got {n}")

    seen_vertices: set[int] = set()
    edges: list[Edge] = []
    for part in partition:
        if not part:
            raise ValueError("Partition parts must be non-empty")
        ordered = sorted(part)
        for v in ordered:
            if not (0 <= v < n):
                raise ValueError(f"Vertex {v} out of range for K_{n}")
            if v in seen_vertices:
                raise ValueError(f"Vertex {v} appears in multiple partition parts")
            seen_vertices.add(v)
        for u, v in pairwise(ordered):
            edges.append(normalize_edge(u, v))

    if len(seen_vertices) != n:
        missing = sorted(set(range(n)) - seen_vertices)
        raise ValueError(f"Partition does not cover all vertices of K_{n}; missing {missing}")

    edges.sort()
    return edges
