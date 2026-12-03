# BranchingProcess

A Lean 4 / Mathlib library for branching processes, branching random walks,
selection, and random-walk small deviations. The tables below list principal
objects and results. Every theorem retains its hypotheses in its Lean signature;
proof-support declarations are documented in their owning modules.

The Lake package is `BranchingProcess`; public modules and library-owned
declarations use `BranchProc`. Import `BranchProc` for the public umbrella, or
a narrow module such as `BranchProc.Combinatorics.BranchingWalk.Walk.Basic`.
Native Mathlib declarations keep their upstream names.

Project site: [overview](https://maix00.github.io/BranchingProcess/),
[mathematical index](https://maix00.github.io/BranchingProcess/mathematics/),
[selected Lean API](https://maix00.github.io/BranchingProcess/api/), and
[mathematical topic catalogue](https://maix00.github.io/BranchingProcess/topics/).

## Trees and stopping lines

| Object | Main properties available | Lean entry |
| --- | --- | --- |
| Ulam–Harris trees and marked trees | Locally finite tree spaces, completeness and density, equivalent tree metrics and their Borel sigma algebras | [`Tree`](BranchProc/Combinatorics/UlamHarris/Tree/) |
| Lines in a forest | Ancestry antichains; meeting every infinite path is a separate property. Ancestral precedence orders lines, and distinct line members have disjoint descendant subtrees | [`Line/Basic`](BranchProc/Combinatorics/UlamHarris/Line/Basic.lean), [`Line/Order`](BranchProc/Combinatorics/UlamHarris/Line/Order.lean) |
| First-entrance and truncated lines | First entrance consists of ancestry-minimal target nodes. Generation truncations are increasing cuts of bounded depth and meet every infinite address path | [`FirstEntrance`](BranchProc/Combinatorics/UlamHarris/Line/FirstEntrance.lean), [`Truncation`](BranchProc/Combinatorics/UlamHarris/Line/Truncation.lean) |
| Optional random lines | Optionality tests `{L ≼ ℓ} ∈ F_ℓ`; countable ancestral suprema remain optional. Simple optional lines in the canonical state model have optional generation truncations. Ancestrally observable first-entrance rules give optional lines; along a fixed path their entrance events equal Mathlib hitting-time events | [`Optional`](BranchProc/Probability/Process/Tree/Line/Optional.lean), [`Supremum`](BranchProc/Probability/Process/Tree/Line/Supremum.lean), [`FirstEntrance`](BranchProc/Probability/Process/Tree/Line/FirstEntrance.lean), [`PathHitting`](BranchProc/Probability/Process/Tree/Line/PathHitting.lean) |
| Information at an optional line | `L ≼ M` implies `F_L ⊆ F_M`; stopping at a deterministic line recovers its past. Ordered optional lines form a native filtration, admitting conditional-expectation martingales and Lévy upward convergence to the generated stopped information. Ordered pasting has an exact stopped-information decomposition on its decision cells | [`Stopped`](BranchProc/Probability/Process/Tree/Line/Information/Stopped.lean), [`Pasting`](BranchProc/Probability/Process/Tree/Line/Pasting.lean), [`Information/Pasting`](BranchProc/Probability/Process/Tree/Line/Information/Pasting.lean) |
| Strong branching at optional lines | Given `F_L`, observed distinct boundary vertices have complete descendant-tree law `⊗ᵢ P_(X_(Rᵢ))`. Localized identities cover empty lines and random cardinality; conditional integration allows nonnegative infinite payoffs depending on the stopped information, with arbitrary measurable states, state-dependent offspring kernels and jointly distributed initial roots | [`State/StrongBranching`](BranchProc/Probability/BranchingProcess/State/StrongBranching.lean) |
| Adapted node many-to-one | For any nonnegative payoff known at each node's generation, `E[∑_u W_u F_u] = E_spine[∑_(u∈spine) F_u]`; active nodes need not form a line | [`Density/AdaptedPayoff`](BranchProc/Probability/BranchingProcess/Spine/Tree/Density/AdaptedPayoff.lean) |
| Optional-line many-to-one and entrance | `E[∑_(u∈L) R_u F_u] = E_spine[∑_(u∈L∩spine) F_u]` for nonnegative stopped-observable payoffs on any optional line; `E[W_L] = P_spine(spine hits L) ≤ 1`, with equality exactly for almost-sure entrance. No generation observability is required | [`LocalBias/StoppingLine/Optional`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Optional.lean) |
| Conditional continuation mass at arbitrary optional lines | From an eligible root, `E[∑_(u∈L) R_u W_(m_u)(T_u) | F_L] = ∑_(u∈L) R_u`; continuation depths may be random and known at the line. Actual ancestral weights have proved stopped measurability and endpoint support; no generation-observability or coverage condition is imposed | [`LocalBias/StoppingLine/Conditional`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Conditional.lean) |
| Finite-generation mass at any optional line | `E[W_n ∣ F_L] = W_(L∧n)`, including unexited generation weights, with no simplicity, coverage or uniform-integrability assumption | [`LocalBias/StoppingLine/FiniteGeneration`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/FiniteGeneration.lean) |
| Generation-truncated line mass | The frozen boundary mass `S_n = ∑_(k<n) A_k + U_n` is a native nonnegative martingale with `E[S_n]=1` and an almost-sure limit. The ordinary generation-density martingale is its empty-line special case | [`LocalBias/StoppingLine/Martingale`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Martingale.lean), [`Density/Martingale`](BranchProc/Probability/BranchingProcess/Spine/Tree/Density/Martingale.lean) |
| Line-mass limits and optional sampling | If `E W_L=1`, generation truncations converge in `L¹` to `W_L` for any optional line. Generation observability additionally identifies the almost-sure martingale limit and gives `W_(L∧n)=E[W_L∣F_n]`. For arbitrary optional `L′≼L` almost surely, `E[W_L∣F_L′]=W_L′`; increasing mean-preserving line families form a native martingale | [`Limit/Convergence`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Limit/Convergence.lean), [`Limit/Generation`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Limit/Generation.lean), [`Limit/Sampling`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Limit/Sampling.lean) |
| Mass loss and line-family limits | For arbitrary optional `L≼M` a.s., `E[W_M∣F_L]≤W_L`, without expected-mass preservation; increasing optional lines form a native supermartingale and have a finite a.s. limit. For simple mean-preserving lines, fixed-generation cut approximation identifies this with the ordinary generation limit, without global UI. For a zero ordinary limit, mean preservation can be omitted | [`Limit/Sampling`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Limit/Sampling.lean), [`Dissection`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Dissection.lean), [`Limit/Increasing`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Limit/Increasing.lean) |
| Discounted random series | A negative exponent slope and identically distributed amplitudes with a finite positive logarithmic moment give a.s. absolute summability, without independence of amplitudes or between amplitudes and exponents. Pairwise independent integrable increments of negative mean supply the slope by native SLLN | [`Sequence/ExponentialSeries`](BranchProc/Probability/Sequence/ExponentialSeries.lean) |
| Growth under the biased law | Infinite limsup of selected address weights under the biased tagged-tree law forces a zero total-density limit under the original law, using the same existing marginal and RN criterion | [`Density/AddressGrowth`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Density/AddressGrowth.lean) |
| Weighted escape | If the weighted membership of every fixed node tends to zero a.s. under the original law, increasing arbitrary optional lines approximate each fixed generation after cutting. Countably infinite offspring slots are allowed. For simple lines this identifies a zero line limit without mean preservation; expected mass one gives identification with any ordinary generation limit | [`Limit/Escape`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Limit/Escape.lean) |
| Weighted dissection | Expected generation mass having no ancestor on `L` tends to zero iff `E W_L=1` iff the biased spine enters `L` almost surely. Increasing weighted-dissecting optional lines have a native mass martingale and an a.s. finite limit; harmonic cases use the same proof | [`LocalBias/StoppingLine/Dissection`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Dissection.lean), [`StoppingLine/Dissection`](BranchProc/Probability/BranchingProcess/Spine/StoppingLine/Dissection.lean) |
| First-entrance exponential mass | For an i.i.d. BRW with boundary-normalized tilt, `E[W_B] = P̂(∃ n, S_n ∈ B) ≤ 1`; expectation is one exactly when the tilted spine enters `B` almost surely | [`Spine/StoppingLine/FirstEntrance`](BranchProc/Probability/BranchingRandomWalk/Spine/StoppingLine/FirstEntrance.lean) |

Life records and child marks are ordinary measurable observations. States are
computed from marks and a measurable update; observing a state can discard
information. Reversible measurable coding preserves the line's information.
The library distinguishes birth-state information from the individual's own
reproduction information.

**Boundary:** strong branching is proved for the canonical discrete
offspring-kernel model. The full-family law requires each observed address to
have countable range; the optional line itself needs no countable-range,
bounded-depth or path-coverage assumption. Continuous-time life-history
models, line-indexed optional
sampling and identification of the truncated-mass limit with `W_L` remain
separate obligations. The latter identification needs expectation preservation. The
first-entrance mass identity above is the additive BRW specialization.
Optionality of generation
truncation is currently proved for ancestrally observable membership rules;
it is not asserted for arbitrary optional lines. Source results and remaining
obligations are recorded in the [formalization checklist](FORMALIZATION_CHECKLIST.md#stopping-and-optional-lines).

## Measure changes and martingales

| Object | Main results available | Lean entry |
| --- | --- | --- |
| Density-ratio decomposition | For sigma-finite measures and any common sigma-finite dominating measure, the infinite density-ratio set supports exactly the singular part | [`Decomposition/DensityRatio`](BranchProc/MeasureTheory/Measure/Decomposition/DensityRatio.lean) |
| Local densities and global change of measure | For finite measures on a generating filtration, finite-stage RN derivatives recover the absolutely continuous density under the base measure. With local AC, their extended limit gives the full Lebesgue decomposition, singularity criteria, and the mass lost at infinity; uniform integrability is equivalent to global AC | [`RadonNikodym/Basic`](BranchProc/Probability/Process/Martingale/RadonNikodym/Basic.lean), [`RadonNikodym/Limit`](BranchProc/Probability/Process/Martingale/RadonNikodym/Limit.lean) |
| Exponential changes of law | One-step spine laws at arbitrary tilt require only unit expected exponential mass. The random-measure tilt admits infinite mass and diffuse measures; normalized cumulants use Mathlib's `Measure.tilted` and only the two required exponential integrals | [`RandomMeasure/ExponentialTilt`](BranchProc/Probability/RandomMeasure/ExponentialTilt.lean), [`Moments/Tilted`](BranchProc/Probability/MeasureTheory/Moments/Tilted.lean) |

## Branching processes and selection

| Object | Main results available | Lean entry |
| --- | --- | --- |
| State-dependent branching process | A native offspring kernel `Q(s)` and measurable update `F(s,e)` induce the offspring-state kernel. The process admits arbitrary joint initial states; generation and stopping-generation conditional product laws follow from optional-line strong branching | [`Offspring/Kernel`](BranchProc/Probability/BranchingProcess/Offspring/Kernel.lean), [`State/StrongBranching`](BranchProc/Probability/BranchingProcess/State/StrongBranching.lean), [`State/Descendants/Observed`](BranchProc/Probability/BranchingProcess/State/Descendants/Observed.lean) |
| Local offspring bias and spine | A measurable density `r(s,ξ,i)` with unit expected sum and eligible selected-child support constructs the entire distinguished tree. Harmonic and state-dependent mean-normalized child weights are specializations | [`LocalBias/Tree`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Tree.lean), [`LocalBias/Normalization`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Normalization.lean) |
| General many-to-one | `E[∑_u R_u F_u(T)] = E_bias[∑_(u in spine) F_u(T)]` for every nonnegative generation-measurable payoff, with no harmonic function, bounded depth or finite offspring mean. `R_u` is the product of local factors | [`LocalBias/ManyToOne`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/ManyToOne.lean), [`LocalBias/Path`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Path.lean) |
| Normal immigration subtrees | At the actual first-normal optional line of a locally biased tree, conditional complete normal-subtree laws are the original laws. Conditioning erased generation density on this line gives an upper bound by its truncated ancestral mass, with no offspring moment or global UI assumption | [`Tree/Immigration`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Tree/Immigration.lean), [`Density/Immigration`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Density/Immigration.lean) |
| Conditional spine address | Given the entire erased tree through depth `n`, the spine address has probabilities `R_z/∑_u R_u`, with positive finite denominator almost surely, for arbitrary admissible family-dependent local bias | [`LocalBias/Density/Conditional`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Density/Conditional.lean) |
| Spine state-path law | For any admissible family-dependent local bias, the observed complete spine path has the native trajectory law of the selected-state kernel and is Markov. The state kernel already needs only s-finite original offspring kernels; harmonic Doob paths specialize this result | [`LocalBias/StateChain/Basic`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StateChain/Basic.lean), [`PathLaw`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StateChain/PathLaw.lean) |
| Density UI and the homogeneous iff criterion | Finite actual spinal prefix supremum and immigration series imply UI. For homogeneous original offspring with unit expected total weight, finite weighted negative log moment and nonzero weighted absolute log moment, UI, unit terminal mean and a nonzero terminal density are equivalent to `E[Y log⁺Y]<∞` and strictly negative weighted log mean. Countably infinite offspring and zero weights are allowed | [`Density/UniformIntegrability`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Density/UniformIntegrability.lean), [`Homogeneous/Convergence/Criterion`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Homogeneous/Convergence/Criterion.lean) |
| Homogeneous spinal law and degeneracy | The actual family/index sequence and its joint log-factor/family-mass scores have their native iid law. Finite weighted absolute log moment gives the logarithmic slope. Positive mean, or zero mean with a nonzero absolute log moment, forces zero original density limit without a family log moment or variance. Infinite family `Y log⁺Y` also forces zero limit when only the selected negative log moment is finite | [`Homogeneous/PathLaw`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Homogeneous/PathLaw.lean), [`LogSlope`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Homogeneous/Convergence/LogSlope.lean), [`Degeneracy`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Homogeneous/Convergence/Degeneracy.lean) |
| Measurable state factors | If `K(s).map (Step.map f) = L(f(s))`, mapping every state by `f` preserves the complete path and tree laws, including arbitrary joint initial states; `f` may be noninjective | [`State/Map`](BranchProc/Probability/BranchingProcess/State/Map.lean) |
| Branching random walk and tilted path | Endpoint, ancestral-path and first-entry formulas derive from the general state-tree many-to-one theorem via complete pre-sampled-field law transport | [`EndpointManyToOne`](BranchProc/Probability/BranchingRandomWalk/Spine/ManyToOne/EndpointManyToOne.lean), [`Path/ManyToOne/Identity`](BranchProc/Probability/BranchingRandomWalk/Spine/Path/ManyToOne/Identity.lean) |
| Positive-weight survival | A mean positive-weight child count above one implies positive-probability existence of an infinite ray of nonzero ancestral products. Countably infinite families and infinite expected total weight are allowed; no normalization or logarithmic moment is required. Physical supercriticality plus normalization alone is disproved by an actual homogeneous counterexample with zero weights | [`Homogeneous/Survival`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Homogeneous/Survival.lean), [`Examples`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Homogeneous/Examples.lean) |
| Covering optional lines | Ordinary density UI implies mean preservation at every optional line covering all realized infinite rays. Increasing generation-observable covering lines with original-law weighted node escape converge a.s. and in `L¹` to the ordinary limit. For the homogeneous model with supercritical mean positive-weight child count, native line-martingale `L¹` convergence to that limit is equivalent to the family-log and strict-drift conditions; UI and line mean one are derived | [`Limit/Coverage`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Limit/Coverage.lean), [`Limit/Criterion`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/StoppingLine/Limit/Criterion.lean) |
| Measurable offspring ordering | Lower-finite potential/old-slot keys give a measurable complete ranked step: every old slot appears exactly once, ties keep their multiplicity, finite supports terminate at their cardinality, and invalid configurations return the empty step. No probability law, exponential weight or nonempty assumption is required. Finite expected exponential weight at any negative parameter implies this domain almost surely, without normalization | [`Step/Ordering/Ranked`](BranchProc/Combinatorics/BranchingWalk/Step/Ordering/Ranked.lean) · [generic enumeration](BranchProc/Combinatorics/Selection/NSelection/Enumeration.lean) · [lawful domain](BranchProc/Probability/BranchingRandomWalk/Step/Ordering/Domain.lean) |
| First-N position measures | Selected threshold counts equal the minimum of capacity and candidate multiplicity in `ℕ∞`. Capped input counts determine the entire selected measure across different labels, ties, infinite families and empty populations. The observation is measurable and gives a common single-step law criterion under a measurable batch change | [Threshold counts](BranchProc/Combinatorics/Selection/NSelection/Mechanism/Infinite/ThresholdCount.lean) · [Counting measure](BranchProc/MeasureTheory/Selection/NSelection/CountingMeasure.lean) |
| Actual N-selected trajectory laws | Raw offspring and any legal local sorting give the same complete ordered-position and endpoint trajectory laws, with multiplicities, extinction and under-capacity initial populations. A.s. finite left sublevels suffice; no moment or normalization condition is needed. Each actual process is identified with the native Ionescu–Tulcea law of the same full-candidate position kernel | [Full path law](BranchProc/Probability/BranchingRandomWalk/Population/Processes/Selected/Observation/PathLaw.lean), [raw/sorted law](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Law/Ordering.lean), [transition kernel](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Law/Transition.lean) |
| Affine selected-process laws | Positive affine increments give the complete raw endpoint path law `a M_n+nb` after any legal local ordering, under nonempty reproduction and finite left sublevels. The same ordering can be reused for the affine potential; its positive-part first moment transfers. A finite positive single-parameter Laplace quantity normalizes `β X+log Φ(β)` without assuming `ψ(β)=0` or a neighboring exponential moment | [Actual affine laws](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Law/Affine.lean), [ordered potentials](BranchProc/Probability/BranchingRandomWalk/Step/Ordering/Affine.lean), [normalization](BranchProc/Probability/BranchingRandomWalk/Assumptions/Normalization.lean) |
| Selection and capacity `N` | Threshold-count domination gives an injective order-preserving matching. Adapted selection and first-`N` populations admit pathwise and probabilistic coupling | [`ThresholdCount`](BranchProc/Combinatorics/Matching/ThresholdCount.lean), [`SelectedPopulation`](BranchProc/Combinatorics/Selection/NSelection/Matching/SelectedPopulation.lean), [`Causal/Restarted/Coupling`](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Law/Causal/Restarted/Coupling.lean) |
| Original-law endpoints and speeds | With `β>0`, `Φ(β)=E Σe^(−βX)=e^(−βv*)`, the original normalized tilted increment `Y=β(X−v*)` centered with variance `σ_Y²>0`, the weak relative reproductive tail and the physical leftmost positive first moment, the actual raw model satisfies `(M_H−v*H)/log N → (−a+π²σ_Y²t/2)/β` in `L¹` for `0≤a≤1`, `H/log³N→t>0`. From any deterministic nonempty cloud of size at most `N`, a.s./`L¹` speeds satisfy `(log N)²(v_N−v*) → π²σ_Y²/(2β)`. Ordering is constructed internally; no derivatives, neighboring exponential moment or raw normalization `Φ(β)=1` are assumed | [Original endpoint](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/EndpointDeviation/Endpoint/Sequence/FirstMoment/Noncentered.lean), [original speed](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/Limit/Noncentered.lean) |
| Conditional selected-population endpoint | From `⌊Nᵃ⌋` initial particles, `a ∈ [0,1]`, at times `n_N/log³ N → t > 0`, the normalized minimum converges in `L¹` to `−a + π²σ²t/2` under the weak reproductive tail, nonempty normalized offspring, centered positive finite spinal variance and the leftmost positive first moment. No separate supercriticality, finite cross weight or positive exponential leftmost moment is required; stronger moments give `L²` | [`FirstMoment/Basic`](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/EndpointDeviation/Endpoint/Sequence/FirstMoment/Basic.lean), [`L2Limit`](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/EndpointDeviation/Endpoint/Sequence/L2Limit.lean) |
| Conditional centered asymptotic speed | For each positive capacity, every deterministic nonempty initial cloud of size at most `N` has the same a.s. and `L¹` speed; `v_N log² N → π²σ²/2` under nonempty boundary-normalized offspring, centered positive finite spinal variance, the weak reproductive tail and the leftmost positive first moment; supercriticality is derived | [`Limit/Speed`](BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/Limit/Speed.lean) |

For a mean-harmonic state kernel, the canonical distinguished tree has one
measurably observed realized spine. Its complete untyped tree law is uniquely
identified by the finite-generation densities
`P_spine(Hₙ∈dx,wₙ=z) = W_z(x) P(Hₙ∈dx)`.
The conditional address formula above specializes to `W_z/∑_u W_u`;
the harmonic spine state path has the canonical Doob-chain law.
See [`Density/FiniteGeneration`](BranchProc/Probability/BranchingProcess/Spine/Tree/Density/FiniteGeneration.lean),
[`Density/Conditional`](BranchProc/Probability/BranchingProcess/Spine/Tree/Density/Conditional.lean),
[`Tree/Observation`](BranchProc/Probability/BranchingProcess/Spine/Tree/Observation.lean),
and [`Tree/PathLaw`](BranchProc/Probability/BranchingProcess/Spine/Tree/PathLaw.lean).
Ordinary descendant trees retain their original conditional product laws
under arbitrary admissible local bias:
[`LocalBias/Tree/Normal`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Tree/Normal.lean).
For each fixed address `u`, the joint law of the complete outside observation
and the event `u ∈ spine` has density `R_u` relative to the original outside
observation:
[`LocalBias/Density/Complement`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Density/Complement.lean).
For arbitrary admissible local family bias, the erased complete tree law satisfies
`P̂ = P.withDensity(W∞) + P̂.restrict {W∞=∞}`, where `W∞=lim Mₙ` in the extended
nonnegative reals. Its density martingale is uniformly integrable exactly when
`P̂ ≪ P`, equivalently `E_P[W∞]=1`; a zero limit under `P` characterizes singularity.
See [`LocalBias/Density/Limit`](BranchProc/Probability/BranchingProcess/Spine/LocalBias/Density/Limit.lean).
This specializes the general finite-measure decomposition in
[`RadonNikodym/Limit`](BranchProc/Probability/Process/Martingale/RadonNikodym/Limit.lean),
without assuming global absolute continuity. The [checklist](FORMALIZATION_CHECKLIST.md#shis-general-spinal-decomposition)
records the remaining optional-line obligations.
The additive BRW specialization now transports the complete field and spine
path laws; its endpoint and first-entry formulas are corollaries of
[`Density/PathPayoff`](BranchProc/Probability/BranchingProcess/Spine/Tree/Density/PathPayoff.lean),
with no parallel branching-expectation induction.

The selected-BRW endpoint and speed entries above use the single `StepLaw`
interface: its measurable ordering has a legal domain of full raw-law measure.
[`StepLaw.ranked`](BranchProc/Probability/BranchingRandomWalk/Step/Ordering/Law.lean)
instantiates it from a.e. lower-finite potential/old-slot keys; a finite Laplace
expectation at any positive parameter supplies that sorting condition without
normalization. Child-count, point-measure, exponential-weight and spine-law
transport use this same domain. Coordinatewise ordering also pushes the raw
independent field law to the ordered field law. This does not itself relabel
whole-tree descendants or prove affine covariance of the selected process.
The actual selected-process affine trajectory law under `Y=θ(X−v*)` is now
proved directly from mark-map field pushforwards. The
[speed audit](docs/architecture/NONCENTERED_SPEED_AUDIT.md) records the proved raw/sorted position and endpoint trajectory laws and the
completed original-tilt, weak-tail and first-moment transports and the
original-coordinate L¹ endpoint/speed entries above. These are finite-variance
results; the full α-stable Mallein speed theorem is not claimed. Sorting assumptions,
fixed-N speed assumptions and critical-correction assumptions remain distinct.

The conditional endpoint and speed declarations follow Theorems 1.1 and 1.2
(including the first-moment formulation) in Wang Yiyang, *Asymptotic Speed of the N-Branching
Random Walk with Infinite Offspring* (Fudan University, 2026). The abstract
branching and selection interfaces do not require that reference's boundary
normalization or additive state space.

## Random walks, Lévy processes and small deviations

| Object | Main results available | Lean entry |
| --- | --- | --- |
| Finite-variance random walks | Horizontal and inclined tube estimates, drawdown estimates, and the linear mean exit-time bound from the boundary, `E[τ_w] ≤ Cw` | [`SmallDeviation`](BranchProc/Probability/Process/RandomWalk/SmallDeviation/), [`ExitTime`](BranchProc/Probability/Process/RandomWalk/Path/Corridor/Horizontal/ExitTime.lean) |
| Scalar stable attraction of Lévy processes | `Sₙ/Bₙ ⇒ μ` implies `X(nt)/Bₙ ⇒ t^(1/α)Z` for every fixed `t ≥ 0`, without moment assumptions. Convergence of the full normalized path laws is reduced to J₁ tightness | [`DomainOfAttraction/RealTime`](BranchProc/Probability/Process/Levy/DomainOfAttraction/RealTime.lean), [`PathLaw`](BranchProc/Probability/Process/Levy/DomainOfAttraction/PathLaw.lean) |
| Rare-noise return blocks | Arbitrary measurable state spaces and correlated update/rejection noise: `bₙν(acceptedₙᶜ)→0` preserves positive block return mass and yields a marked survival lower bound for **every** total horizon; no variance or prescribed block scale. Functional block limits yield marked endpoint returns uniformly on an interior core; stable attraction derives the source clock and its non-unit block amplitude | [`Marked/StableBlocks`](BranchProc/Probability/Process/RandomWalk/SmallDeviation/Marked/StableBlocks.lean), [`Marked/PathLawLower`](BranchProc/Probability/Process/RandomWalk/SmallDeviation/Marked/PathLawLower.lean), [`Step/Noise/Retention`](BranchProc/Probability/Kernel/Step/Noise/Retention.lean), [`Return/NoiseRestriction`](BranchProc/Probability/Kernel/Survival/Return/NoiseRestriction.lean) |
| Moment-free maximal inequalities | Ottaviani's bound `q P(∃t∈[l,r], a+b<‖X(t)−X(l)‖) ≤ P(a<‖X(r)−X(l)‖)` for independent-increment right-continuous paths in a normed additive group, when every terminal remainder has probability at least `q` of size at most `b`; no stationarity, moments or zero start | [`IndepIncrements/Maximal/RightContinuous`](BranchProc/Probability/Process/IndepIncrements/Maximal/RightContinuous.lean); [finite normed-group form](BranchProc/Probability/Sequence/Maximal/Ottaviani.lean) |
| Moment-free càdlàg regularity | Stationary independent increments, a.e. measurable coordinates and a.e. right-continuous paths imply a.e. càdlàg paths in a complete normed additive commutative group; no moments, zero start or state-space separability. For zero start this constructs the existing Lévy object | [`IndepIncrements/Regularity`](BranchProc/Probability/Process/IndepIncrements/Regularity.lean), [`Levy/Regularity`](BranchProc/Probability/Process/Levy/Regularity.lean) |
| Right-continuous modifications | Coordinatewise right-continuous modifications are indistinguishable; a càdlàg modification therefore transfers left limits to the original right-continuous process, under an arbitrary measure | [`Path/Regularity/RightContinuous`](BranchProc/Probability/Process/Path/Regularity/RightContinuous.lean) |
| Stable-attraction corridors | Actual process corridor probabilities satisfy open/closed bounds at every width, exact limits outside a countable set of widths, and the rounded inverse-time comparison `mₙ=⌊κ(a xₙ)⌋`; no finite variance or boundary-null premise | [`Corridor/FixedWidth`](BranchProc/Probability/Process/Levy/DomainOfAttraction/Corridor/FixedWidth.lean), [`Corridor/InverseTime`](BranchProc/Probability/Process/Levy/DomainOfAttraction/Corridor/InverseTime.lean) |
| Independent-increment corridor blocks | Full-horizon upper bounds use complete range blocks; lower bounds use endpoint-return blocks covering the horizon, including its remainder. Fixed-cut product identities require no stable law or zero start | [`IndepIncrements/Corridor`](BranchProc/Probability/Process/IndepIncrements/Corridor) |
| Lévy path prefixes | Arbitrary real horizons and spatial factors use the same canonical law. Every fixed deterministic horizon is a.s. continuous at its endpoint, so terminal-left modification preserves the law and the inner/outer probabilities of arbitrary source path events | [`PathLaw/Prefix`](BranchProc/Probability/Process/Levy/PathLaw/Prefix.lean), [`PathLaw/TerminalLeft`](BranchProc/Probability/Process/Levy/PathLaw/TerminalLeft.lean) |
| Full-horizon corridor escape rate | For right-continuous zero-start stationary independent-increment processes under scalar stable attraction, the original index-one centering, `κ(Bₙ)/n→1`, `xₙ→∞`, `xₙ/Bₙ→0`, and two-sided stable mass, the actual corridor through real `Tₙ/n→ℓ` is eventually positive and `κ(xₙ) log P(corridor)/n→ℓ*C`, with stable range constant `C<0`; no extra moment, target tightness or boundary-null premise | [`Corridor/LogarithmicRate`](BranchProc/Probability/Process/Levy/DomainOfAttraction/Corridor/LogarithmicRate.lean) |
| Uniform source endpoint rate | Under the same scalar-attraction assumptions, at every real `Tₙ/n→ℓ>0`, `κ(xₙ) log P(corridor and endpoint window)/n→ℓ*C` uniformly over each fixed interior starting interval. The open terminal window need only intersect the corridor interior; no moment or boundary-nullity premise | [`Corridor/EndpointLogarithmicRate`](BranchProc/Probability/Process/Levy/DomainOfAttraction/Corridor/EndpointLogarithmicRate.lean) |
| Stable random-walk functional limit | For `0<α<2`, actual uncentered scalar attraction to a stable law constructs its original path law and full J₁ convergence at the original normalization, with strict stability derived and no supplied tightness, process or extra moment. The explicit sine-centering condition is still used at index one; variable blocks follow from the general path-limit transfer | [`PathLaw/FromIncrementLaw`](BranchProc/Probability/Process/RandomWalk/FunctionalLimit/Stable/PathLaw/FromIncrementLaw.lean), [`NormalizedStep/BlockLimit`](BranchProc/Probability/Process/RandomWalk/FunctionalLimit/NormalizedStep/BlockLimit.lean) |
| Stable Lévy functional limit | For `0<α≤2`, scalar attraction with the original sine centering at index one gives actual continuous-time J₁ tightness and convergence to a specified strictly stable Lévy path law. The Gaussian endpoint uses normal-domain truncation and no finite-variance or full-prefix positivity premise | [`DomainOfAttraction/PathLaw`](BranchProc/Probability/Process/Levy/DomainOfAttraction/PathLaw.lean) |
| Source finite-partition energy rate | Under the same scalar attraction, every continuous-admissible step corridor has eventual positive probability and normalized log limit `C*2^α*energy`; includes infinite-width cells, with no added source moment or boundary-nullity premise. General M-class rates follow through the entry below | [`Partition/Energy`](BranchProc/Probability/Process/Levy/DomainOfAttraction/Partition/Energy.lean) |
| Mogul'skii small deviations | Discrete stable-domain, stable-process, finite-variance and actual homogeneous-process path-class rates. Theorem 4 covers the original relative M class with unique positive energy and matching inner/outer rates, without target measurability or extra source moments | [`Mogulskii/Theorems`](BranchProc/Probability/Process/RandomWalk/SmallDeviation/Mogulskii/Theorems.lean) · [source M rate](BranchProc/Probability/Process/Levy/DomainOfAttraction/PathClass/Rate.lean) |

The Mogul'skii entry identifies Theorems 1–4 of A. A. Mogul'skii (1974),
[*Small Deviations in a Space of Trajectories*, English translation (1975)](https://doi.org/10.1137/1119081). Each entry records its exact
hypotheses and path-space convention; general relative-M targets use matching
inner and outer probabilities rather than an implicit measurability assumption.
The finite-variance energy coefficient remains `−π²σ²/2`.

## Build and contribute

Lean and dependencies are pinned in [`lean-toolchain`](lean-toolchain),
[`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json).

```sh
lake env true  # materialize the exact Git dependencies in lake-manifest.json
python3 scripts/check.py --scope full
# After local proof edits:
python3 scripts/check.py
```

The first checkout uses the explicit full scope; later local proof changes use
affected checks by default. See [verification](docs/development/VERIFICATION.md)
for public-interface escalation, advisory proofs and measured reports. Request a
dependency download cache only when one is available for the pinned revision.
Keep `.lake/build` for incremental builds. A missing fork download cache
means uncached modules must be built locally; it does not invalidate existing
local build artifacts. Refresh dependency revisions only intentionally.

Import the narrow owning module. Reusable objects and theorems live in their
mathematical domain; `Lemmas/` contains only theorem-specific proof support.
See [architecture](ARCHITECTURE.md), [contributing](CONTRIBUTING.md), the
[proof checklist](FORMALIZATION_CHECKLIST.md), and [release checks](RELEASE.md).
Questions and contributions are welcome through GitHub issues and pull
requests, or **wang_yi_yang@foxmail.com**.

The Lean library uses [Apache 2.0](LICENSE). Dependencies retain their own
licenses; the surrounding LaTeX template is separately licensed.
