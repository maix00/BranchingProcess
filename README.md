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
| Spine change of measure | General local bias, harmonic specializations, tree density, path many-to-one and actual finite-generation MRCA second-moment bounds |
| Selection | Measurable legal-domain sorting, population coupling, actual trajectory laws and affine covariance |
| Random walks / Lévy processes | IID/kernel paths, functional limits, finite-variance and stable small deviations |
| N-selection limits | Original raw-law leftmost-particle-position L¹ limits for 0≤a≤1 and fixed-N speed a.s./L¹ with the precise log⁻² correction, under positive affine normalization, centered finite positive spine variance, weak reproductive tail and leftmost positive first moment |

Source-faithful reproductions and independent verification belong to
[BranchingProcessResearch](https://github.com/maix00/BranchingProcessResearch);
numerical experiments to [BranchingProcessSim](https://github.com/maix00/BranchingProcessSim);
website/rendering to [BranchingProcessWeb](https://github.com/maix00/BranchingProcessWeb). The public site keeps its existing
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
[Continuous marked corridors](BranchProc/Probability/Process/RandomWalk/SmallDeviation/Marked/Moving/StableRate.lean)
have the full-grid rate `κν(aₙ) log(infₓ pₙ(x))/n → d C 2^α ∫(g−f)^(-α)`,
uniformly over any compact initial interval strictly inside the initial section.
The event includes generations 0 through n and all n joint marks; every block
uses the same cutoff. The proof retains only raw stable attraction, the
small-deviation scale and the explicit mark-tail condition, without additional
increment moments. The original stable-law constant and raw clock are identified
across the marked lower and unmarked upper arguments.

The continuous-corridor upper bound is uniform over **all** initial positions,
without a mark-tail assumption. Its supremum has the same raw-clock logarithmic
rate; starts outside the initial section contribute zero. See
[uniform continuous corridors](BranchProc/Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Stable/Discrete/FromIncrementLaw/Path/Uniform.lean).
For branching paths, the first-crossing bound gives the finite sum of weighted
spinal prefix probabilities before a terminally collapsing corridor. The general
sibling-continuation estimate uses an actual relative sibling-weight budget,
without a finite cross moment or an unjustified whole-family-tail substitution.

For ordinary BRW with a stable spine, the [linear-barrier survival upper](BranchProc/Probability/BranchingRandomWalk/Spine/Barrier/StableUpper.lean)
proves `P(∃|u|=n: V(u_j)≤θ a_n j/n)≤exp(a_n(−w+ε))` eventually
for every ε>0, under the original exponential normalization, stable attraction
and critical balance `a_n κ_X(a_n)/n→1`. The positive root satisfies
`θ=K w^(−α)−w/(α+1)`, with the actual raw-clock escape coefficient K.
No finite cross moment, original-increment variance or finite offspring
assumption is added. The matching survival lower bound remains separate.

Source chronology, AI proof-generation contributions and the limits of known
attribution are recorded in [ACKNOWLEDGEMENTS.md](ACKNOWLEDGEMENTS.md).
