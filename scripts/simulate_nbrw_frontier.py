#!/usr/bin/env python3
"""Offline, seeded Monte Carlo for the appendix's N-branching random walk.

The default run uses N=1000, a=1/2, and scaled observation times 0.2, 0.4,
and 0.6. It records the minimum position from independent trajectories and
reports sample standard deviations, standard errors, and descriptive normal
approximation intervals. The output JSON is suitable for static web pages.

The model matches the numerical-simulation appendix: each parent has
1 + Bernoulli(exp(1/pi^2)-1) children, each with an independent Normal(2/pi^2,
2/pi^2) displacement, and each generation retains the N leftmost children.
This is a finite-N illustration, not a proof or a statistical claim about the
asymptotic theorem.

Examples:
  python3 scripts/simulate_nbrw_frontier.py
  python3 scripts/simulate_nbrw_frontier.py --N 500 --a 0.5 --t 0.2 0.4 0.6 \
      --replicates 24 --seed 20261202 --output docs/visualizer/data/nbrw-frontier.json
"""
from __future__ import annotations

import argparse
import hashlib
import heapq
import json
import math
import platform
import random
import statistics
import sys
import time
from pathlib import Path
from typing import Any


SCRIPT_VERSION = 1
DEFAULT_SEED = 20261202
DEFAULT_TIMES = (0.2, 0.4, 0.6)
MAX_SCALED_TIME = 1.0
DEFAULT_CANDIDATE_BUDGET = 50_000_000
P_TWO = math.expm1(1.0 / math.pi**2)
DISPLACEMENT_MEAN = 2.0 / math.pi**2
DISPLACEMENT_VARIANCE = 2.0 / math.pi**2
DISPLACEMENT_SD = math.sqrt(DISPLACEMENT_VARIANCE)


def derived_seed(master_seed: int, replicate: int) -> int:
    """Give each replicate a deterministic, separately seeded RNG stream."""
    payload = f"branchingprocess-nbrw-v{SCRIPT_VERSION}:{master_seed}:{replicate}".encode()
    return int.from_bytes(hashlib.sha256(payload).digest()[:8], "big")


def select_leftmost(candidates: list[float], capacity: int) -> list[float]:
    """Return all candidates if below capacity, otherwise the capacity minima."""
    if capacity < 1:
        raise ValueError("capacity must be positive")
    if len(candidates) <= capacity:
        return sorted(candidates)
    return heapq.nsmallest(capacity, candidates)


def advance_generation(positions: list[float], capacity: int,
                       rng: random.Random) -> tuple[list[float], int]:
    """Generate every child, then apply leftmost-N selection."""
    candidates: list[float] = []
    for position in positions:
        has_extra_child = rng.random() < P_TWO
        candidates.append(position + rng.gauss(DISPLACEMENT_MEAN, DISPLACEMENT_SD))
        if has_extra_child:
            candidates.append(position + rng.gauss(DISPLACEMENT_MEAN, DISPLACEMENT_SD))
    return select_leftmost(candidates, capacity), len(candidates)


def validate_parameters(capacity: int, exponent: float, times: list[float],
                        replicates: int, candidate_budget: int) -> None:
    if capacity < 2:
        raise ValueError("N must be at least 2 so log(N) is positive")
    if not math.isfinite(exponent) or not 0.0 <= exponent <= 1.0:
        raise ValueError("a must be finite and in [0, 1]")
    if not times:
        raise ValueError("provide at least one scaled observation time t")
    if any(not math.isfinite(t) or not 0.0 < t <= MAX_SCALED_TIME for t in times):
        raise ValueError(f"each t must be finite and in (0, {MAX_SCALED_TIME:g}]")
    if len(set(times)) != len(times):
        raise ValueError("observation times must be unique")
    if replicates < 2:
        raise ValueError("at least 2 replicates are required to estimate sampling error")
    if candidate_budget < 1:
        raise ValueError("candidate budget must be positive")


def summarize(values: list[float]) -> dict[str, Any]:
    mean = statistics.mean(values)
    sample_sd = statistics.stdev(values) if len(values) >= 2 else None
    standard_error = sample_sd / math.sqrt(len(values)) if sample_sd is not None else None
    return {
        "mean": mean,
        "sample_standard_deviation": sample_sd,
        "standard_error": standard_error,
        "normal_approx_95_half_width": 1.96 * standard_error if standard_error is not None else None,
    }


def run_experiment(capacity: int, exponent: float, times: list[float],
                   replicates: int, master_seed: int,
                   candidate_budget: int = DEFAULT_CANDIDATE_BUDGET) -> dict[str, Any]:
    validate_parameters(capacity, exponent, times, replicates, candidate_budget)
    log_capacity = math.log(capacity)
    observations_by_generation: dict[int, list[int]] = {}
    generations = [math.floor(t * log_capacity**3) for t in times]
    for observation_index, generation in enumerate(generations):
        observations_by_generation.setdefault(generation, []).append(observation_index)

    max_generation = max(generations)
    candidate_upper_bound = 2 * capacity * max_generation * replicates
    if candidate_upper_bound > candidate_budget:
        raise ValueError(
            "conservative work bound exceeds --candidate-budget: "
            f"2*N*max_generation*replicates = {candidate_upper_bound:,} > "
            f"{candidate_budget:,} candidate positions"
        )

    observations: list[list[float]] = [[] for _ in times]
    replicate_seeds = [derived_seed(master_seed, index) for index in range(replicates)]
    candidate_positions_generated = 0
    started = time.perf_counter()
    initial_size = math.floor(capacity**exponent)

    for replicate_seed in replicate_seeds:
        rng = random.Random(replicate_seed)
        positions = [0.0] * initial_size
        for index in observations_by_generation.get(0, []):
            observations[index].append(positions[0])

        for generation in range(1, max_generation + 1):
            positions, generated = advance_generation(positions, capacity, rng)
            candidate_positions_generated += generated
            for index in observations_by_generation.get(generation, []):
                observations[index].append(positions[0])

    elapsed_seconds = time.perf_counter() - started
    observation_records = []
    for t, generation, raw_values in zip(times, generations, observations):
        scaled_values = [position / log_capacity for position in raw_values]
        stats = summarize(scaled_values)
        observation_records.append({
            "scaled_time": t,
            "generation": generation,
            "theoretical_limit": t - exponent,
            "raw_frontier_positions": raw_values,
            "scaled_frontier_positions": scaled_values,
            "mean_scaled_frontier": stats["mean"],
            "sample_standard_deviation": stats["sample_standard_deviation"],
            "standard_error": stats["standard_error"],
            "normal_approx_95_half_width": stats["normal_approx_95_half_width"],
        })

    return {
        "schema_version": 1,
        "model": {
            "initial_population": "floor(N^a), all particles start at 0",
            "offspring": "1 + Bernoulli(q)",
            "q": P_TWO,
            "displacement_distribution": "Normal(mean, variance), independent across children and of offspring count",
            "displacement_mean": DISPLACEMENT_MEAN,
            "displacement_variance": DISPLACEMENT_VARIANCE,
            "selection": "retain the N leftmost children each generation",
            "scaled_limit_reference": "t - a for this parameter choice",
        },
        "parameters": {
            "N": capacity,
            "a": exponent,
            "t": times,
            "replicates": replicates,
            "seed": master_seed,
        },
        "randomness": {
            "generator": "Python random.Random (MT19937) with gauss()",
            "replicate_seed_derivation": "first 64 bits of SHA-256 over version, master seed, and replicate index",
            "python_version": platform.python_version(),
            "replicate_seeds": replicate_seeds,
            "reproducibility_note": "Reproduces within the recorded Python implementation/version; floating-point library differences may affect final bits across platforms.",
        },
        "error_method": {
            "sample_standard_deviation": "unbiased sample SD across independent replicate trajectories",
            "standard_error": "sample SD / sqrt(replicates)",
            "interval": "mean +/- 1.96 standard errors (descriptive normal approximation, not an exact finite-sample interval)",
        },
        "cost": {
            "generations_per_replicate": max_generation,
            "candidate_positions_generated": candidate_positions_generated,
            "conservative_candidate_position_bound": candidate_upper_bound,
            "candidate_budget": candidate_budget,
            "elapsed_seconds": elapsed_seconds,
        },
        "observations": observation_records,
    }


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--N", dest="capacity", type=int, default=1_000,
                        help="selection capacity (default: 1000)")
    parser.add_argument("--a", dest="exponent", type=float, default=0.5,
                        help="initial population exponent in [0,1] (default: 0.5)")
    parser.add_argument("--t", dest="times", type=float, nargs="+", default=list(DEFAULT_TIMES),
                        help="one or more scaled observation times in (0,1] (default: 0.2 0.4 0.6)")
    parser.add_argument("--replicates", type=int, default=24,
                        help="number of independent trajectories (default: 24)")
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED,
                        help=f"master random seed (default: {DEFAULT_SEED})")
    parser.add_argument("--candidate-budget", type=int, default=DEFAULT_CANDIDATE_BUDGET,
                        help="maximum conservative child-position count (default: 50,000,000)")
    parser.add_argument("--output", type=Path,
                        help="write web-ready JSON to this path (default: print JSON to stdout)")
    args = parser.parse_args(argv)
    try:
        args.result = run_experiment(args.capacity, args.exponent, args.times,
                                     args.replicates, args.seed, args.candidate_budget)
    except ValueError as error:
        parser.error(str(error))
    return args


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    rendered = json.dumps(args.result, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
        print(f"Wrote {args.output} ({args.result['cost']['candidate_positions_generated']:,} candidate positions, "
              f"{args.result['cost']['elapsed_seconds']:.3f}s)")
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
