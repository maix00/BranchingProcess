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
assumption is added. The [common-clock bounds](BranchProc/Probability/BranchingRandomWalk/Spine/Barrier/StableBounds.lean)
and [large-time form](BranchProc/Probability/BranchingRandomWalk/Spine/Barrier/StableClock.lean)
combine both directions using the same derived constants.

Source chronology, AI proof-generation contributions and the limits of known
attribution are recorded in [ACKNOWLEDGEMENTS.md](ACKNOWLEDGEMENTS.md).

The stable branching-barrier lower bound now also derives actual finite marked
second moments and survival probabilities from normalization, scalar stable
attraction and the weighted reproductive tail, for countable offspring alphabets.
Its coefficient keeps the original increment clock; no finite family or cross
moment is assumed. See the [survival lower bound](BranchProc/Probability/BranchingRandomWalk/Spine/Barrier/StableLower.lean)
and [marked-corridor moments](BranchProc/Probability/BranchingRandomWalk/Spine/Path/SecondMoment/Marked/Corridor.lean).

Countable-offspring selection has a same-batch restart comparison for arbitrary
dominated initial clouds. Actual stopped duration/displacement pairs are jointly
IID, and a first moment gives the coordinate-speed bound E[D]/E[T]. A bounded
selected offspring subfamily with mean greater than one gives the one-sided
cost estimate E[D_+;A] <= H M P(A) + H N E[(Xi_0)_+] exp(-γ N), uniformly in
the deadline, crossing slope and event. This uses no second moment or event/
displacement independence. Nonempty supercritical offspring supply this subfamily;
no bounded selector is an extra hypothesis of the original-law estimate.
The [stable speed theorem](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Stable/Speed.lean)
now derives fixed-N a.s./L¹ endpoint speeds and κ_X(log N)v_N→K for
minimum selection (the reflected speeds tend to −K). It applies to arbitrary
countable raw offspring indices, 0<α≤2, exponential normalization, nonempty
supercritical offspring, the original weighted reproductive tail and the
one-sided leftmost first moment. No extremal-child second moment is required.
Here κ_X(R)=R²/E[X²;|X|≤R] uses the tilted original increment law; K is
identified by that clock and the stable escape law. This is not a joint
population/time L¹ limit. The literal all-positive exact-root infimum in
Mallein (1.7) is refuted as a normalizer even for every nondegenerate Gaussian
law: it tends to zero. The [unit original-clock construction](BranchProc/Probability/Distributions/Stable/Attraction/Norming/Rescaling/UnitClock.lean)
provides the corrected diverging norming and rescales the limiting stable law
consistently. The [large-time corridor rates](BranchProc/Probability/Process/Stable/SmallDeviation/EscapeRate/LongTime.lean)
identify the corresponding positive escape constant, including closed boundaries
and terminal time, without a boundary-null assumption. This correction is not
claimed equivalent to the literal printed root convention.

For fixed N, the [same-population common-speed theorem](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/Limit/InfiniteOffspring/CommonSpeed.lean)
gives a single a.s./L¹ speed for every rank and every deterministic full initial
cloud. It uses nonempty supercritical ordered offspring, EΣexp(−X_i)=1 and
the first child's square moment; no stable-attraction or reproductive-tail
assumption is needed. The [uniform diameter bound](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/Selection/InfiniteOffspring/Diameter.lean)
is C[N(log N+log y)/y]² after C(log N+log y) generations. The
[other endpoint's variational formula](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/Limit/InfiniteOffspring/Variational.lean)
identifies a given L¹ speed with inf over positive n of E[max X_n]/n for
left selection, using only the first-child first moment. This concerns ranks
within one process; reflection alone would change the selection mechanism.

## Related work

Three independent Lean 4 projects formalize neighbouring material on Bienaymé–Galton–Watson
trees. They are related work, not sources of the theorems in this repository; no equivalence
of encodings, endorsement or proof reuse is claimed. The statements below are conventions of
each public interface, not transfer results.

- [TauCetiProject/TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap), roadmap
  [`BienaymeGaltonWatsonTrees`](https://github.com/TauCetiProject/TauCetiRoadmap/blob/c515f7fe4018a46822c558b2d308e8c4b689a3d8/TauCetiRoadmap/BienaymeGaltonWatsonTrees/README.md)
  at merge commit `c515f7fe4018a46822c558b2d308e8c4b689a3d8` (PR #3511), is a human-owned
  roadmap. Its addresses are words of positive integers, and a locally finite tree is a
  canonical finite degree function `d : List ℕ → ℕ`. Its `Suggested.lean` states the headline
  targets with `sorry` (only two short lemmas and one instance check have proofs), so the
  roadmap specifies targets rather than supplying proofs. It cites this repository under
  “related work, not sources of the targets above” and uses none of its declarations.
- [igor-kortchemski/random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean)
  `v1.0.1` (tag commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`) is a released, checked
  library. Its finite plane trees use zero-based child indices; its locally finite trees are
  canonical fields with positive indices, converted explicitly. It also has a size-biased
  spinal tree law, local limits under its stated hypotheses, and independent vertex marks.
- [sascha2718/lean-branching-processes](https://github.com/sascha2718/lean-branching-processes)
  (commit `ebaa105f6d34bab0c44b7d9c1d5de0a055c806ae`) is a sorry-free library for
  Galton–Watson trees over the bounded alphabet `Fin N`: `Word N = List (Fin N)`, and its law
  `treeLaw θ` is a measure on realized subtrees.

The interfaces differ on five points:

- *Addresses.* Tau Ceti and the locally finite layer of random-trees-lean index children from
  `1` and restrict to canonical finite degree functions. `BranchProc` uses the unrestricted
  address set `TreeNode α = List α`, with `𝕍 = TreeNode ℕ`: child labels are zero-based `Nat`
  slot labels, and no canonical degree function is imposed.
- *Labels and marks.* `TreeNode α` is arbitrary in `α`, and a step is `ι → Option X`, that is,
  an optional child per slot; `Mark α M = TreeNode α → M` marks every address. Tau Ceti and
  random-trees-lean use unlabelled plane trees; lean-branching-processes uses the bounded
  labels `Fin N`; random-trees-lean additionally has independent vertex marks.
- *Offspring size.* Each of the three projects is locally finite or bounded (finite degree
  functions, or `Fin N`). `BranchProc` imposes no local finiteness: `ι` is countable, and
  infinite offspring is treated explicitly.
- *Presampled field versus realized genealogy.* `GaltonWatson.law` keeps the complete
  presampled offspring field in its carrier, and `law_stepField` recovers the field law; the
  realized tree is an observation. Tau Ceti’s `bgwLaw` and random-trees-lean’s `bienaymeLaw`
  are laws on realized locally finite trees, and lean-branching-processes’ `treeLaw` is a law
  on realized subtrees.
- *Spines.* Tau Ceti’s `kestenLaw` is the size-biased tree with one infinite spine, built from
  `spineStepLaw`; its Kesten local limits are roadmap targets, not proved there.
  random-trees-lean `v1.0.1` provides a size-biased spinal tree law. `BranchProc`’s
  `LocalBias` is a general local density change of measure on offspring families and a
  distinguished child, not the Kesten tree, and this repository states no Kesten local limit.

General definitions and proved countable probability results are kept separate. The tree and
step definitions of `BranchProc` are general in the label type, while its probability theorems
carry explicit countability and measurability hypotheses. Of the three sources, the roadmap is
a target specification and the other two are proof libraries with their own checked scope; this
repository claims only what is proved in `BranchProc`.
