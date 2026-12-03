# BranchingProcess

Reusable Lean 4 / Mathlib mathematics under `BranchProc`: Ulam–Harris trees,
state-dependent branching kernels, stopping lines and strong branching,
local-bias spines and many-to-one formulas, selection processes, and random-walk
small deviations. Principal theorem signatures retain their actual hypotheses.

The Lake package is `BranchingProcess`. Import `BranchProc` or a narrow module.
Pinned dependencies are in `lakefile.toml` / `lake-manifest.json`.

```sh
lake build
python3 scripts/check.py --scope full
```

Core checks cover production, direct API regressions, named axiom inventories,
import layering and style. They require neither Node, a website nor simulation.
`Lemmas/` contains proof support, not a second public implementation.

## Principal mathematical interfaces

| Object | Established interface |
| --- | --- |
| Ordered trees and lines | Locally finite tree geometry; ancestry antichains and stopped information |
| General state branching | State-dependent offspring kernels, complete-tree laws and strong branching at optional lines |
| Spine change of measure | General local bias, harmonic specializations, tree density and path many-to-one |
| Selection | Measurable legal-domain sorting, population coupling, actual trajectory laws and affine covariance |
| Random walks / Lévy processes | IID/kernel paths, functional limits, finite-variance and stable small deviations |
| N-selection limits | Original raw-law endpoint L¹ limits for 0≤a≤1 and fixed-N speed a.s./L¹ with the precise log⁻² correction, under positive affine normalization, centered finite positive spine variance, weak reproductive tail and leftmost positive first moment |

Source-faithful reproductions and registration packages belong to the separate
BranchingProcessResearch project; numerical experiments to BranchingProcessSim;
website/rendering to BranchingProcessWeb. The public site keeps its existing
canonical URL, https://maix00.github.io/BranchingProcess/.

Complete mathematical proofs remain in this repository. Literature reproductions,
website and simulation sources are separately maintained; no Palomar registration
is planned.

Scalar attraction to any stable law (0<α≤2) gives convergence of the actual
normalized random-walk paths in the Skorokhod J₁ topology. No extra index-one
centering, finite increment variance, or assumed path tightness is required.
The stable law and normalization are preserved. For a Gaussian limit N(0,v),
the original clock satisfies κν(Bₙ)/n→1/v even for infinite increment variance.

Horizontal marked stable corridors have eventually positive probability pₙ
and the full-horizon rate `κν(aₙ) log(pₙ)/Hₙ → d C/((upper−lower)/2)^α`.
The raw clock d and the original stable escape constant C are derived from
scalar attraction. The entry covers every 0<α≤2, including arbitrary index-one drift and Gaussian domains;
displacement and mark may be correlated. The same horizontal rate holds
for terminal-window probabilities uniformly over compact initial intervals. Their
actual horizon Hₙ need not have a limiting ratio to n; eventual positivity
and κν(aₙ)/Hₙ→0 suffice, with the cutoff kept separate. See
[StableRate](BranchProc/Probability/Process/RandomWalk/SmallDeviation/Marked/StableRate.lean)
for all scale and tail hypotheses. The unmarked
[upper bound](BranchProc/Probability/Process/RandomWalk/SmallDeviation/HorizontalTube/StableUpper.lean)
is uniform over all initial positions and needs no mark-tail hypothesis.
The [moving-corridor partition bound](BranchProc/Probability/Process/RandomWalk/SmallDeviation/Marked/Moving/Partition.lean)
identifies the actual joint-IID path probability with the clocked killed
kernel, and multiplies uniform horizontal cell-window bounds through a finite
partition, preserving the common mark cutoff. The continuous moving-boundary
energy limit is not yet included in that marked result.
