"""Tests for round-robin colourings, non-cyclic factorizations, partition forests, and the BFS verifier."""

from __future__ import annotations

import unittest

from wild_numbers import (
    conjectured_wild_number,
    forest_from_partition,
    is_colour_connecting,
    round_robin_colouring,
    validate_colouring,
    verify_wild_set,
)
from wild_numbers.factorizations import (
    colouring_cycle_fingerprint,
    cycle_switched_colouring,
    k8_nonisomorphic_colourings,
    latin_1factorization,
    non_cyclic_switched_1factorization,
    puncture_even_colouring,
    steiner_1factorization,
    twisted_doubled_colouring,
)

OPTIMAL_ODD_PARTITIONS: dict[int, tuple[tuple[int, ...], ...]] = {
    3: ((0, 1, 2),),
    5: ((0, 1, 2, 3, 4),),
    7: ((0, 1, 3), (2, 4, 5, 6)),
    9: ((0, 1, 3), (2, 4, 7), (5, 6, 8)),
    11: ((0, 1, 3), (2, 4, 5, 9), (6, 7, 8, 10)),
}


class TestCore(unittest.TestCase):
    def test_round_robin_colourings(self) -> None:
        for n in range(3, 21):
            validate_colouring(n, round_robin_colouring(n))

    def test_bound_formula(self) -> None:
        expected = {3: 2, 4: 2, 5: 4, 6: 4, 7: 5, 8: 5, 9: 6, 10: 6, 11: 8, 12: 8, 13: 9, 14: 9}
        for n, val in expected.items():
            self.assertEqual(conjectured_wild_number(n), val)
        for odd_n in range(3, 101, 2):
            self.assertEqual(conjectured_wild_number(odd_n), odd_n - (odd_n // 3))

    def test_small_witnesses(self) -> None:
        for odd_n, partition in OPTIMAL_ODD_PARTITIONS.items():
            wild = forest_from_partition(odd_n, partition)
            sizes = tuple(sorted((len(p) for p in partition), reverse=True))

            res_odd = verify_wild_set(odd_n, round_robin_colouring(odd_n), wild)
            self.assertTrue(res_odd.is_colour_connecting)
            self.assertTrue(res_odd.matches_conjecture)
            self.assertTrue(res_odd.is_forest)
            self.assertEqual(res_odd.component_sizes, sizes)
            self.assertEqual(res_odd.failing_colours, ())

            res_even = verify_wild_set(odd_n + 1, round_robin_colouring(odd_n + 1), wild)
            self.assertTrue(res_even.is_colour_connecting)
            self.assertTrue(res_even.matches_conjecture)
            self.assertTrue(res_even.is_forest)
            self.assertEqual(res_even.component_sizes, sizes + (1,))

    def test_tree_topology_invariance(self) -> None:
        matchings = round_robin_colouring(7)
        path_forest = [(0, 1), (1, 3), (2, 4), (4, 5), (5, 6)]
        star_forest = [(0, 1), (0, 3), (2, 4), (2, 5), (2, 6)]
        self.assertTrue(verify_wild_set(7, matchings, path_forest).is_colour_connecting)
        self.assertTrue(verify_wild_set(7, matchings, star_forest).is_colour_connecting)

    def test_failing_wild_sets(self) -> None:
        res_k9 = verify_wild_set(
            9, round_robin_colouring(9), forest_from_partition(9, [(0, 3, 6), (1, 4, 7), (2, 5, 8)])
        )
        self.assertFalse(res_k9.is_colour_connecting)
        self.assertTrue({3, 4, 5}.issubset(set(res_k9.failing_colours)))

        res_k7 = verify_wild_set(7, round_robin_colouring(7), [(0, 1)])
        self.assertFalse(res_k7.is_colour_connecting)
        self.assertGreater(len(res_k7.failing_colours), 0)

    def test_verifier_rejects_invalid_inputs(self) -> None:
        matchings = round_robin_colouring(5)
        valid_w = [(0, 1), (1, 2), (2, 3), (3, 4)]

        with self.assertRaises(ValueError):
            verify_wild_set(5, matchings, valid_w + [(1, 0)])
        with self.assertRaises(ValueError):
            is_colour_connecting(5, matchings, valid_w + [(1, 0)])

        dedup = verify_wild_set(5, matchings, valid_w + [(1, 0)], allow_duplicates=True)
        self.assertTrue(dedup.is_colour_connecting)
        self.assertEqual(dedup.wild_size, 4)

        for bad_edge in [(0, 5), (-1, 2), (2, 2)]:
            with self.assertRaises(ValueError):
                verify_wild_set(5, matchings, [(0, 1), bad_edge])
            with self.assertRaises(ValueError):
                is_colour_connecting(5, matchings, [(0, 1), bad_edge])

        corrupted = [list(m) for m in matchings]
        corrupted[0] = [(0, 1), (0, 2)]
        with self.assertRaises(ValueError):
            verify_wild_set(5, corrupted, valid_w)

    def test_partition_validation(self) -> None:
        with self.assertRaises(ValueError):
            forest_from_partition(5, [(0, 1), (1, 2, 3, 4)])
        with self.assertRaises(ValueError):
            forest_from_partition(5, [(0, 1), (2, 3)])
        with self.assertRaises(ValueError):
            forest_from_partition(5, [(0, 1, 2, 3, 4), ()])

    def test_noncyclic_factorizations_and_puncturing(self) -> None:
        k8_classes = k8_nonisomorphic_colourings()
        self.assertEqual(len(k8_classes), 6)
        for _, mats in k8_classes:
            validate_colouring(8, mats)
            validate_colouring(7, puncture_even_colouring(8, mats))

        rho10_fp = colouring_cycle_fingerprint(10, round_robin_colouring(10))
        sw10_fp = colouring_cycle_fingerprint(10, cycle_switched_colouring(10, round_robin_colouring(10)))
        self.assertNotEqual(rho10_fp, sw10_fp)

        validate_colouring(12, latin_1factorization(12, 0))
        rho14_fp = colouring_cycle_fingerprint(14, round_robin_colouring(14))
        for cand in (
            twisted_doubled_colouring(7),
            steiner_1factorization(14, 0),
            steiner_1factorization(14, 1),
            latin_1factorization(14, 0),
            non_cyclic_switched_1factorization(14, 0),
        ):
            validate_colouring(14, cand)
            self.assertNotEqual(colouring_cycle_fingerprint(14, cand), rho14_fp)
            validate_colouring(13, puncture_even_colouring(14, cand))


if __name__ == "__main__":
    unittest.main()
