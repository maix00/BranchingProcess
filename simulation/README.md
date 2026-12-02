# BranchingProcess simulation tools 0.1.1

A small independently installable Python CLI, reusing the repository's original
seeded N-BRW simulation implementation. It has no runtime dependencies and does
not require Lean or a browser. The old `scripts/simulate_nbrw_frontier.py` command
remains a compatibility entry point, not a duplicate model implementation.

```
python3 -m venv .venv
. .venv/bin/activate
python -m pip install ./simulation
branchingprocess-sim --N 64 --a 0.5 --t 0.5 1 --replicates 8 --seed 20261202 --output result.json
```

A useful question is how finite-capacity endpoint error changes with initial
exponent at fixed capacity/time. Compare runs with a=0, 0.5 and 1; report the
mean discrepancy from the asymptotic reference together with Monte Carlo error.
A finite-N endpoint ratio is not an estimate of the infinite-time speed without
a separate burn-in/time analysis. This CLI does not perform that speed analysis.

The offspring count is 1+Bernoulli(exp(1/pi²)-1); displacements are independent
Normal(2/pi², 2/pi²), also independent of count. Boundary normalization is exact:
E[number]*E[exp(-X)] = exp(1/pi²)*exp(-1/pi²) = 1. Exponential tilting shifts the
Gaussian mean to zero and preserves variance 2/pi², so pi²*sigma²/2=1. Bounded
child count and Gaussian moments meet the theorem's moment and reproductive-tail
conditions. This is a finite-offspring example of the general model, not a
simulation of all possible infinite families.

Only the N leftmost children survive selection; population below capacity is
not padded. Every replicate has a separately derived fixed seed. Observation
times within one replicate share the same trajectory. The reported intervals
are descriptive mean +/-1.96 SE summaries, not exact finite-sample coverage and
not bounds on finite-N bias. Small examples are installation/diagnostic runs,
not evidence proving convergence. Full random seed, Python version, generation
count, raw observations and conservative work budget are recorded in JSON.

No package-index registration or binary release is implied. Install from the
versioned repository snapshot specified on the website. For fully offline use,
prepare a wheel with `python -m pip wheel --no-deps ./simulation` and install it
from that local file in the target environment.

For a self-contained versioned experiment artifact:

```
branchingprocess-compare-a --output-dir experiment --source-ref YOUR_SOURCE_COMMIT
```

This core command needs no runtime dependency. It produces `experiment.json`
using the documented `research-experiment-v1` schema, including the question,
model conditions, parameters/units, master and replicate seeds, repetitions,
uncertainty, all raw runs, a result table and the reproduction command. To also
produce an exportable scientific SVG, install `./simulation[plots]` and add
`--svg`; plotting uses Matplotlib's noninteractive Agg backend. The website is
not imported or needed by either command. Assets can be copied to any static
host or notebook. No website build runs a simulation.


## Positive-time endpoint transient

`branchingprocess-trajectories --output-dir trajectory --N 256 --a 0 0.5
--replicates 12 --seed 20261202 --source-ref SOURCE_COMMIT` exports independent
raw histories, model/seed/uncertainty metadata and a `frontier-trajectory-v1`
schema. Add `--svg` with the optional plots dependency to export each revealed
history as an SVG frame. No website module is imported. A document component
can consume those frames to animate without performing simulation.

This experiment asks how the frontier leaves its deterministic zero initial
value. For positive a, the positive-time reference t-a has right limit -a at
zero, so it cannot be used as an initial condition. The static reference is
open at zero. Time coordinates use the realized integer generation divided by (log N)^3; requested times and downward generation rounding are recorded separately. All frames share fixed axes, raw replicate paths, a sample mean
and descriptive mean +/-1.96 SE band. They do not establish a convergence rate
or uniform path convergence. The old small error-bar comparison is retained
only as an installation diagnostic under `examples/initial-exponents`.
