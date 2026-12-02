"""Small deterministic checks for the offline N-BRW simulator."""
from __future__ import annotations

import math
import random
import unittest

from scripts import simulate_nbrw_frontier as simulation


class NBrwSimulationTests(unittest.TestCase):
    def test_selection_keeps_exactly_the_leftmost_capacity(self):
        self.assertEqual(
            simulation.select_leftmost([3.0, -4.0, 9.0, 1.0, 5.0], 3),
            [-4.0, 1.0, 3.0],
        )

    def test_small_population_is_not_padded_to_capacity(self):
        rng = random.Random(7)
        selected = simulation.select_leftmost([2.0, -1.0], 8)
        self.assertEqual(selected, [-1.0, 2.0])
        next_generation, generated = simulation.advance_generation([0.0], 8, rng)
        self.assertIn(len(next_generation), (1, 2))
        self.assertEqual(generated, len(next_generation))

    def test_seed_reproduces_observations(self):
        kwargs = dict(capacity=40, exponent=0.5, times=[0.3, 0.7],
                      replicates=5, master_seed=123456)
        first = simulation.run_experiment(**kwargs)
        second = simulation.run_experiment(**kwargs)
        first["cost"].pop("elapsed_seconds")
        second["cost"].pop("elapsed_seconds")
        self.assertEqual(first, second)

    def test_times_use_floor_of_scaled_generation(self):
        result = simulation.run_experiment(
            capacity=20, exponent=0.5, times=[0.25], replicates=3, master_seed=9)
        expected = math.floor(0.25 * math.log(20) ** 3)
        self.assertEqual(result["observations"][0]["generation"], expected)

    def test_error_summary_uses_sample_sd_over_sqrt_replicates(self):
        summary = simulation.summarize([1.0, 2.0, 3.0])
        self.assertEqual(summary["mean"], 2.0)
        self.assertAlmostEqual(summary["sample_standard_deviation"], 1.0)
        self.assertAlmostEqual(summary["standard_error"], 1 / math.sqrt(3))
        self.assertAlmostEqual(summary["normal_approx_95_half_width"], 1.96 / math.sqrt(3))

    def test_conservative_budget_stops_large_runs_before_simulation(self):
        with self.assertRaisesRegex(ValueError, "conservative work bound"):
            simulation.run_experiment(
                capacity=10_000, exponent=0.5, times=[1.0], replicates=100,
                master_seed=1, candidate_budget=50_000)

    def test_invalid_parameters_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "a must"):
            simulation.run_experiment(20, 1.1, [0.5], 3, 1)
        with self.assertRaisesRegex(ValueError, "at least 2 replicates"):
            simulation.run_experiment(20, 0.5, [0.5], 1, 1)
        with self.assertRaisesRegex(ValueError, "unique"):
            simulation.run_experiment(20, 0.5, [0.5, 0.5], 3, 1)


if __name__ == "__main__":
    unittest.main()
