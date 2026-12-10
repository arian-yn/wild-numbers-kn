"""Verification and SAT/DRAT certification package for wild numbers of complete graphs."""

from __future__ import annotations

from .round_robin import (
    Edge,
    Matching,
    conjectured_wild_number,
    forest_from_partition,
    normalize_edge,
    round_robin_colouring,
    validate_colouring,
)
from .verifier import VerificationResult, is_colour_connecting, verify_wild_set

__all__ = [
    "Edge",
    "Matching",
    "VerificationResult",
    "conjectured_wild_number",
    "forest_from_partition",
    "is_colour_connecting",
    "normalize_edge",
    "round_robin_colouring",
    "validate_colouring",
    "verify_wild_set",
]
