# Fixed-address spinal densities and optional-line pasting

## Source proof and mathematical scope

The spinal density argument follows Zhan Shi, *Branching Random Walks*,
Lecture Notes in Mathematics 2151 (Springer, 2015), Chapter 4, §4.5,
proof of Theorem 4.3, (4.12)–(4.13), followed by (4.11) and Theorem 4.4(i),
(4.9). [DOI 10.1007/978-3-319-25372-5](https://doi.org/10.1007/978-3-319-25372-5);
[author lecture notes](https://igor-kortchemski.perso.math.cnrs.fr/MAP575/docs/brw.pdf).

The canonical state-kernel tree and its original normal/distinguished
reproduction rules are retained. At each induction step, the terminal address
is fixed. Independent ordinary-parent families are integrated with their
original laws; the distinguished parent contributes the fixed child's ratio
`h(child)/h(parent)`. Appending the last generation is the induction in
Shi (4.13). Retaining an arbitrary measurable finite-history payoff expresses
the same ordinary-branch integration without introducing separate symbols for
the functions obtained by integrating each sibling subtree. Source finite
cylinder products, including the factored payoffs in (4.13), are covered by
this statement. The proof sums over terminal addresses only afterward.

For untyped history `Hₙ` and fixed address `z`, the results are

$$E_{\rm spine}[1_{\{w_n=z\}}g(H_n)]
 =E[W_z(H_n)g(H_n)],\qquad
 \mathcal L_{\rm spine}(H_n)=\mathcal L(H_n)\,\sum_z W_z.$$

`addressWeight_eq_endpointRatio` identifies the successive ratios with

$$W_z=1_{\{\text{all strict ancestors have finite positive weight}\}}
       \frac{h(x_z)}{h(x_\varnothing)}.$$

The root is finite and positive. An endpoint of weight zero contributes zero;
infinite weights can occur only on null sets relevant to the density. The
mean-harmonic condition is required only at finite positive-weight states.
Ordinary zero-weight branches are retained and can return to positive-weight
states, but this does not restore their ancestral spinal weight. A regression
checks a positive-weight endpoint below a zero-weight ancestor in the
constant-family binary tree.

The normalized total mass has expectation one. The finite marginals identify
the **complete untyped tree law** by projective-limit uniqueness. No assertion
of a global density at infinity is made. The conditional location is

$$P_{\rm spine}(w_n=z\mid H_n)=\frac{W_z(H_n)}{\sum_u W_u(H_n)},$$

and the denominator is positive and finite almost surely under the changed
law. The information here is the entire untyped finite tree, not just the
spine states. `untypedHistory` makes its comap sigma algebra explicit.

`spinePrefix` and `spineRay` read addresses using the existing
`distinguishedState` observer after mapping distinguished values to their
addresses. There is no second choice or tree construction. Their measurability
and almost-sure identification with the realized unique ray justify the
measurable joint representation `t ↦ (erase(t), spineRay(t))`.
`condLExp_treeKernel_spinePrefix` uses these actual observed addresses.
The already proved `Tree/PathLaw.lean` supplies the complete Doob state-path
law and Markov property of this same spine.

The stopped-information result follows the definitions in J. D. Biggins and
A. E. Kyprianou, *Measure change in multitype branching* (2004), §6,
pp. 556–557, [DOI 10.1239/aap/1086957585](https://doi.org/10.1239/aap/1086957585).
For `L ≼ M`, `A ∈ F_L`, and the existing pasted line `N`, it proves

$$B\in F_N\quad\Longleftrightarrow\quad
 B\cap A\in F_L\ \text{ and }\ B\cap A^c\in F_M.$$

This is a consequence of the definitions, not attributed as a numbered
result of that reference. Neither a branching law nor exhaustion of rays is
assumed. The regression uses a later-line event supported on the later
pasting cell. The general strong branching property at optional lines has its separate
owner in `BranchProc/Probability/BranchingProcess/State/StrongBranching.lean`.

## Pinned Mathlib review and direct reuse

Checked revision: `26573066084e6e2aa8526ea358bc43b66d96f970`.
The current official documentation was also inspected; the pinned source
and compiled declarations determine the APIs used here.

| Mathematical operation | Native interface used |
| --- | --- |
| Split coordinate products and keep the selected parent independent of the rest | `iIndepFun_infinitePi`, `iIndepFun.indepFun_set`, `IndepFun.map_prod_eq_prod_map_map`, `Measure.infinitePi_map_pi` |
| Reassemble the selected coordinate and its complement | `Equiv.piEquivPiSubtypeProd`, `MeasurableEquiv.piEquivPiSubtypeProd`; the proof-local notation uses their inverse, not a new coordinate constructor |
| Append one generation of the existing finite-history law | `Kernel.partialTraj_succ_of_le`, `Kernel.lintegral_map`, `Kernel.lintegral_comp`, `Kernel.lintegral_id_prod`, native `IicProdIoc` and `piSingleton` |
| Uniqueness of the complete tree law | `isProjectiveLimit_nat_iff`, `IsProjectiveLimit.unique`, with the existing list/tuple equivalence |
| Conditional spine distribution | `rnDeriv_map`, `Measure.rnDeriv_restrict_self`, `Measure.rnDeriv_withDensity`, `condLExp_congr_ae`, `withDensity_mul` |
| Read a measurable actual spine | Existing `distinguishedState` and its native countable-coordinate measurability proof; `List.ofFn_succ'`, `List.getLastD_concat` |

Official documentation:
[conditional expectations and Radon–Nikodym derivatives](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/ConditionalExpectation/RadonNikodym.html),
[measurable equivalences](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/MeasurableSpace/Embedding.html),
[projective-limit uniqueness](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Constructions/Projective.html).

The removed public `BranchProc/Probability/Kernel/IonescuTulcea/PartialTraj.lean`
wrapper is not restored. A private proof step specializes the native
composition identities to the existing branching generation kernel.
The removed generic countable-evaluation/unique-value interfaces are not
restored either. No dependency revision is changed.

## Ownership and visibility

- `Tree/Density/Weight.lean`: public mathematical ancestral and total weights,
  their measurability, and the endpoint/root telescoping identity.
- `Tree/Density/FiniteGeneration.lean`: principal arbitrary-depth and
  complete-tree marginal results, including normalization.
- `LocalBias/Density/Conditional.lean`: principal conditional spine-location
  identities for arbitrary admissible family bias. `Tree/Density/Conditional.lean`
  specializes them to harmonic state weights.
- `Tree/Observation/Path.lean`: reusable state, address, and ray observations;
  these complete constructions remain outside `Lemmas/`.
- `LocalBias/Lemmas/`: the single tagged-generation assembly and fixed-address
  induction for arbitrary local family bias. The former harmonic-only
  `Tree/Density/Lemmas/` files are removed. Harmonic density entries now
  specialize `LocalBias/Density/Basic`, with no second probability induction.
- `LocalBias/StateChain/{Basic,Generation,PathLaw}.lean`: the selected-state
  projection, whole-generation observation law, and complete native path law.
  The former harmonic-only `Tree/Lemmas/Generation.lean` is removed; its
  historical argument is preserved in the advisory Shi state-path entry.
- `Process/Tree/Line/Information/Pasting.lean`: a reusable stopped-information
  theorem independent of branching models.

The harmonic tree subject has seven direct Lean files; its density
subdirectory contains the mathematical harmonic specializations. The
local-density core has eight direct semantic modules and two implementation
files. The general probabilistic line subject still has eight direct files;
its new information theorem is grouped under `Information/`.

## Remaining boundaries

The ancestral mass is now a native `Martingale`, derived as the empty-line
special case in `Tree/Density/Martingale.lean`; see
`OPTIONAL_LINE_MANY_TO_ONE_AUDIT.md`. The changed-measure uniform-integrability
criterion and renewal/barrier BRW instantiations remain separate obligations in `FORMALIZATION_CHECKLIST.md`. These are not
assumptions in the proved fixed-address, tree-law, or conditional-location
results. No global absolute continuity of infinite-horizon tree laws or
strong branching at arbitrary optional lines is inferred from them.

The 2026-11-23 local-density generalization is audited in
[LOCAL_SPINE_BIAS_AUDIT.md](LOCAL_SPINE_BIAS_AUDIT.md). Its structural
observations are independent of harmonicity and now live in
`Tree/Observation/Path.lean`.

## Local densities and terminal absolute continuity (2026-11-30)

The supplied Fudan University *Branching random walk* lecture notes (Fall
2023), p. 14, distinguish local absolute continuity on every finite-stage
sigma-algebra from absolute continuity on the generated terminal
sigma-algebra. They cite Durrett, *Probability: Theory and Examples*, whose
fourth edition (2010), §5.3.3, treats density martingales (ISBN
978-0-521-76539-8). The supplied copy does not identify its author.

Reviewed pinned Mathlib `2657306608`, including
`toReal_rnDeriv_trim`, `Measure.integrable_toReal_rnDeriv`,
`Measure.setIntegral_toReal_rnDeriv`, `setIntegral_trim`,
`ae_eq_condExp_of_forall_setIntegral_eq`, the native martingale convergence
and conditional-expectation convergence theorems, and
`ext_of_generate_finite`. Mathlib's existing `toReal_rnDeriv_trim` assumes
**global** absolute continuity. It must not supply that stronger assumption
to a proof claiming only local absolute continuity.

`Probability.Process.Martingale.RadonNikodym.Basic` owns the resulting generic
measure-theoretic statements. It uses native restrictions and RN derivatives
instead of defining a new density-process object. The martingale and
constant L¹-norm results allow any preordered time set, a finite changed
measure, and a sigma-finite base filtration. No tree, offspring law,
harmonicity, probability normalization or global absolute continuity is
used. Under a finite base measure the discrete-time densities converge
almost everywhere. If the stages generate the ambient sigma-algebra,
uniform integrability closes the law to `μ.withDensity (ofReal X∞)`;
consequently it is equivalent to global absolute continuity. In the latter
case the limit is the native global RN derivative, both almost everywhere
and in L¹. The finite-base hypothesis in convergence results is inherited
from the native tools, not asserted to be mathematically necessary.

The proof of closure integrates the martingale's conditional-expectation
identity on finite-stage events, then uses the native finite-measure
pi-system uniqueness theorem. It is a general UI closure argument. The complete singular-part
decomposition and the changed-measure extended limit are now provided by
`RadonNikodym/Limit.lean`, as detailed below. Their concrete application to
the complete spinal tree law remains separate. No pre-existing branching proof is replaced
and no alternative tree construction is introduced.

The required regression checks arbitrary preordered times and absence of
probability hypotheses. It also uses two mutually singular Dirac measures
with the trivial filtration: their local restrictions agree and do produce
a density martingale, despite failure of global absolute continuity. This
example also checks why the generating hypothesis belongs in the terminal
criterion, not in the basic martingale theorem. Same-proof helpers are
local; the event-integral assembly is private, and the initial seven public results are complete reusable statements outside
`Lemmas`.

## Extended density limits and the full singular part (2026-11-30)

The source on p. 14 of the supplied *Branching random walk* notes uses
`ρ=(P+Q)/2`. The implementation uses `ρ=ν+μ`: the native convergence tools
only need finite measures, so the probability normalization and its factor
two are unnecessary. Both finite measures may have arbitrary, including zero,
total mass. No standard-Borel, countable-space or branching assumption is added.

The static result is independently stronger: for any sigma-finite `μ,ν,ρ`
with `μ≪ρ` and `ν≪ρ`, the set where `(dν/dρ)/(dμ/dρ)=∞` supports exactly
`ν.singularPart μ`. This belongs in
`BranchProc/MeasureTheory/Measure/Decomposition/DensityRatio.lean`, namespace
`MeasureTheory.Measure`, not under a probabilistic model. It reuses native
`rnDeriv_eq_div`, `rnDeriv_mul_rnDeriv'`, `singularPart_eq_restrict`, and
`rnDeriv_add_singularPart`. Their current official interface was compared
with the pinned source:
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.html>.

For a generating discrete filtration, `RadonNikodym/Limit.lean` first proves
RN convergence under the base measure without **any** local-AC assumption.
The limit is the global RN derivative of the absolutely continuous part; it
is not a density of the full changed measure when singular mass exists.
Under finite-stage AC the same mixture argument also applies under `ν+μ`,
where the extended limit `D∞` can be infinite. The complete identity is
`ν = μ.withDensity D∞ + ν.restrict {D∞=∞}`. The restriction is the native
singular part, not a second singular-measure construction. The limit is the
actual `limsup` of native finite-stage RN derivatives, not an assumed limit.

The source's corollaries follow: global AC is equivalent to finite `D∞`
under `ν` and to `∫D∞ dμ=ν(univ)`; complete singularity is equivalent to
`D∞=∞` under `ν`, or `D∞=0` under `μ`. The latter zero-limit criterion needs
no local AC. The probability expectation-one formula is tested as a
specialization, not maintained as a parallel public theorem. These results
supply the measure-change step used by Kesten–Stigum/Biggins; neither of
those complete branching martingale criteria is thereby asserted formalized.

The former flat martingale module is split into `RadonNikodym/Basic.lean`
and `RadonNikodym/Limit.lean`, with no old-path shim. The globally-AC pointwise
assertion now specializes the unrestricted RN limit theorem. Its old native
Levy step remains private as the base of the mixture argument; L¹ convergence
continues to use the native conditional-expectation theorem. Thus there is
one mixture proof and no competing density-process or tree-law interface.
The two mixture-convergence steps and the limsup assembly stay private in
`Limit.lean`; no `Lemmas` directory is needed for these same-file helpers.
The production and test directories mirror the mathematical owners.


## Complete tree application of the density limit (2026-11-30)

The p. 14 density-limit theorem now applies to the **existing** state-tree
law and the erased marginal of `LocalBias.treeKernel`. It does not construct
another tree measure or assume global absolute continuity. The only branching
hypotheses are those already needed by the admissible local bias: a Markov
offspring-state kernel, measurable local factors, unit expected total bias,
existing eligible selected-child support, and countable measurable child slots.
No harmonic function, finite offspring mean, second moment or UI is added.
The singular part is retained; expectation one and UI are equivalent criteria
for its absence, rather than assumptions silently supplied to the decomposition.

Reviewed the pinned Mathlib `2657306608` APIs `trim_comap_apply`,
`map_trim_comap`, `setLIntegral_map`, `rnDeriv_withDensity`,
`Martingale.congr` and `uniformIntegrable_congr_ae`. The observation-density
transport needs no finiteness and belongs in `BranchProc/MeasureTheory/Measure/WithDensity`.
The finite histories generate the complete tree product sigma algebra for
arbitrary child indices, so that deterministic property belongs in
`State/Observation/History`; countability is only retained where the branching
law and address sums need it.

The former `LocalBias/Density.lean` is now `Density/Basic.lean` for the unique
fixed-address induction, `FiniteGeneration.lean` for forgetting the selected
address, and `Limit.lean` for native RN identification and terminal laws.
This groups the new density family rather than adding more flat peer files.
There is no old-path alias. The old harmonic finite-history summation was
**generalized with the same proof**, not replaced by another reference route;
its public entry now specializes the general theorem. Harmonic `totalWeight`
is likewise defined through the general address sum. Its martingale entry
specializes the arbitrary-local-bias RN martingale. The former empty-line
assembly was an internal corollary, not a displaced independent source proof;
the full stopped-line martingale proof and `truncatedMass_empty` identity
remain in their original production owners. Same-file transport helpers remain
private; no new `Lemmas` grouping or competing process interface is introduced.

Regression coverage includes a sibling-dependent bias which cannot be a
parent/child-state weight ratio, arbitrary (not assumed countable) indices
for history generation, observation-density transport without finite measures,
and axiom checks for all new principal interfaces. These results do not prove
the full Biggins or Kesten–Stigum moment criteria for particular branching laws.


## Conditional address under arbitrary local bias (2026-11-30)

Reviewed the supplied Springer book, Zhan Shi, *Branching Random Walks*,
Lecture Notes in Mathematics 2151 (2015), Theorem 4.4(i), (4.9), printed
pp. 34–35 (PDF pp. 44–45), DOI 10.1007/978-3-319-25372-5. The theorem
conditions on the whole untyped finite tree, not just the spine state path.
Its numerator includes ancestral eligibility. The PDF was rendered to check
the equation and the following assertion that its denominator is positive.
The joint finite-tree/address density is the same input used in the supplied
Fudan *Branching random walk* notes (Fall 2023), in the size-biased BRW
construction preceding (5), pp. 19–21. No claim that a full Biggins moment
criterion follows from this conditional formula is made.

The local-bias version uses the same proof: identify the joint fixed-address
submeasure and the erased finite-history law; use finite total mass to cancel
`M_n`; then apply native RN/conditional-expectation identities. The product
`R_z` replaces the harmonic factor without imposing any harmonic function,
finite offspring mean, second moment, standard Borel state space, or global
absolute continuity. Admissibility is the existing condition constructing the
biased tree, not an additional regularity condition for a new conditional law.
The fixed-address submeasure identity and normalization were lifted with
unchanged arguments into `LocalBias/Density/FiniteGeneration`; their harmonic
entries now specialize that owner.

Pinned Mathlib `2657306608` and its official conditional-expectation RN
interface were checked: `rnDeriv_map`, `rnDeriv_restrict_self`,
`rnDeriv_withDensity`, `withDensity_mul`, `condLExp_congr_ae`, and
`ae_of_ae_map`. Its general `rnDeriv_withDensity_right` requires nonvanishing
density under the base law; that is not supplied here (ordinary trees may
have zero ancestral mass). The existing source cancellation correctly handles
that zero case using `R_z ≤ M_n`; it is retained instead of adding a stronger
hypothesis just to apply the right-density lemma.

`Tree/Observation/History` now owns `untypedHistory erase n`, defined from
native `State.treeHistory`. It accepts arbitrary ordinary and distinguished
state spaces and a measurable erasure map, not a subtype tied to a harmonic
function. Existing callers explicitly use `Subtype.val`. No old signature,
path alias or parallel observation is retained. `LocalBias/Observation` owns
the almost-sure ray/prefix identifications; their harmonic wrappers call it.
There are eight direct public modules in `LocalBias`, with the coherent
multi-file density family grouped below `Density/`. These are reusable
observations and conditional formulas, so none belongs in `Lemmas/`.
Same-file proof support remains private or inside proof bodies.

The recovered harmonic conditional proof at source revision
`f2e7516ae1fb2560871a637a2dceb44977715082` is preserved as an advisory
`LiteratureProofTest/Shi2015/ConditionalSpine` entry. It retains the original
finite-density cancellation and positivity proofs rather than calling the
new conditional theorem. Its manifest records source correspondence and
its axiom reports are registered centrally. Required regressions use a
sibling-dependent bias, which cannot be represented by a parent/child-state
weight ratio, and an arbitrary erasure between different state spaces.


The one-family interfaces `lintegral_biasedFamilyChild_eq_conditional`,
`ae_biasedFamily_totalWeight`, and `ae_biasedFamilyChild_eligible` expose
their actual hypothesis: finite total
child weight almost everywhere under `Q(s)`. The former harmonic identity and
finite-parent assumption were used solely to infer that a.s. finiteness.
Finite expectation is not required; neither biased measure has to be normalized.
The same zero-total case and density cancellation remain in the proof. A
mass-two non-harmonic family regression checks the distinction. The old source
assumptions still imply the displayed a.s. hypothesis by native `ae_lt_top`;
no changed proof strategy or source error is asserted.

The generic `LocalBias.ae_familyChildKernel_eligible` now takes only the
measurable domain/densities and zero density outside eligible existing children
at the current state. It requires neither `IsAdmissible`, unit total mass nor
membership of the parent in the eligible domain. Its original proof already
used only these data. The unique-ray and induction callers now supply those
fields explicitly. The harmonic chosen-child support entry derives from this
general theorem under a.s. finite total weight, removing its separate normalized
Doob-marginal proof. Four state/tree clients derive the needed a.s. finiteness
from their existing harmonic hypotheses using native `ae_lt_top`.
The recovered harmonic Doob-marginal route is retained independently in
`LiteratureProofTest/Shi2015/FamilySelection`, with its exact old assumptions
and a manifest distinguishing semantic source correspondence from a claim that
every historical implementation step appears verbatim in the book. A separate
unnormalized local-bias support regression guards the absence of unit-mass and
parent-eligibility assumptions.


## General local-bias spine-state path law (2026-11-30)

Source comparison: Shi, *Branching Random Walks*, LNM 2151 (Springer, 2015),
Theorem 4.4(ii), (4.10), printed p. 35 and proof pp. 38–39,
DOI 10.1007/978-3-319-25372-5; supplied Fudan *Branching random walk* notes
(Fall 2023), the increment-law argument following (5), p. 21.
The finite-path payoff formula of Shi remains owned by `LocalBias.Path` and
its single many-to-one proof. The existing whole-path implementation identifies
the one-generation transition and applies generic trajectory-map uniqueness;
that implementation has now been generalized without another path constructor.

`LocalBias/StateChain/Basic` projects the existing `familyChildKernel` to its
selected eligible state using native map, input comap and output comap. This
state kernel has no exceptional default and no new offspring measure. Its
projection and one-brood observation identities take only measurable local
densities/domain and current-parent support, without unit-mass normalization.
Normalization requires the existing local admissibility fields, but only an
s-finite original kernel. A Markov original kernel
is retained where constructing the full normal/distinguished tree needs it.
No harmonic function, offspring-count moment, order, Borel-state regularity or
uniform integrability is added. `stateKernel_map` proves the exact relation
to the already constructed joint family/child law.

The harmonic state transition retains its native `doobTransformOnPositive`
definition: its construction and normalization interfaces allow weaker index
measurability than the joint family/child observation requires. Forcing those
interfaces through the new projection would add assumptions. Instead
`eligibleStateKernel_eq_stateKernel` identifies them under their common
hypotheses; the harmonic one-brood observation now specializes the general one
and weakens its original-kernel hypothesis from Markov to s-finite. The harmonic
complete tree-path and Markov assertions specialize the new general path law.
The additive BRW path adapter continues its meaningful Doob-to-increment kernel
identification; its tree-path transport now reaches the same generic proof,
without changing the actual tilted walk or imposing new moments.

Pinned Mathlib `2657306608` and its official Ionescu–Tulcea trajectory interface
were checked. Native `Kernel.comapRight`, `MeasurableEmbedding.map_comap`,
`Kernel.traj`, map measurability and Markov normalization are reused; complete
observed-law identification calls the existing `Kernel.map_eq_trajMeasure`
and `isMarkovChain_traj_historyKernel`. There is no repeated extension theorem
or second Markov process realization.

The reusable whole-generation projection identity is public in
`StateChain/Generation`, because it applies to any population with one
specified distinguished parent, independently of sampling that population
from the tree law or of the eventual path proof. Its normal-brood helpers
remain private in that file. Native-generation uniqueness is a law-support
observation in `LocalBias/Observation`; the identical private proof formerly
in the fixed-address induction was removed and both callers use that owner.
The former harmonic-only `Tree/Lemmas/Generation` module was removed, with no
shim. No reusable observation or kernel identity was moved into `Lemmas/`.

The recovered harmonic generation/path proof, including its private one-parent
Doob calculation, is preserved in `LiteratureProofTest/Shi2015/StatePath`,
with source checkout `3c27c695f1ea7eab898688c162aaad7eb6f32727` and published
Lean revision `4cd1eb6dc95a20baaf89ba581d7ca54fe1063938`. Its source record
separates the historical whole-path implementation from a claim to reproduce
literally every printed line of Shi's finite-payoff proof. Required regressions
exercise family-dependent bias, full native path equality and Markov property;
s-finite-only kernel signatures guard against introducing a probability
hypothesis into one-generation statements. All public declarations remain
in their mathematical namespaces, and the advisory proofs are not dependencies
of production or required regressions.


## Homogeneous offspring joint law and original-law moments (2026-12-02)

Source rechecked: Russell Lyons, *A Simple Path to Biggins' Martingale
Convergence for Branching Random Walk*, original 1997 publication, corrected
author version dated 20 April 2012, construction pp. 3–4, (3) p. 4 and proof
of (iv) ⇒ (iii), p. 5, https://rdlyons.pages.iu.edu/pdf/biggins3.pdf.
The source conditions on both spinal families and the chosen children.
The already identified selected-state path alone does not recover the family
amplitudes, or establish independence of successive family/index observations.

The deterministic `Spine.distinguishedIndex` observation and
`Tree/Observation/Offspring.familyChild` recover that information, even when
several children have exactly the same state. Their inverse identity is a
measurable observation of the existing role-tagged family, not a second
biased law. These complete reusable observations belong outside `Lemmas/`.
`LocalBias/Tree/Family` proves that actual distinguished reproduction has
exactly the existing `familyChildKernel`. This identification requires only
measurable density/domain and current-parent support, with an s-finite
original kernel; neither normalization nor eligible-root probability is
assumed. Its whole-generation specialization needs a Markov original kernel
and admissibility to construct that generation, but does not require other
parents to be ordinary or unique.

`LocalBias/Homogeneous/Basic` embeds any parent-independent family/index
density r(ξ,i) using `ofFamilyDensity`, with all parent states eligible.
For constant original reproduction μ, admissibility follows exactly from
measurable coordinate densities, E_μ Σᵢrᵢ=1 and zero density at absent slots.
There is no offspring-count moment, positivity-at-every-child, real/additive
state or logarithmic moment requirement. The joint family/index law is
constant in the parent state, also at a specified actual generation parent.
The required test instantiates this with rᵢ=w(childᵢ), deriving support rather
than requiring it as a new model assumption.

`Homogeneous/Moments` derives absolute-moment integrability directly as
Σᵢ ∫ rᵢ |g(ξ,i)| dμ < ∞, and family-only integrability as
∫ Y |g(ξ)| dμ < ∞, Y=Σᵢrᵢ. In particular the required regression checks
both the log-factor condition and precisely Y log⁺Y. Signed means are
Σᵢ ∫ rᵢ g(ξ,i) dμ. A.s. finiteness of each density, needed by Mathlib's
signed withDensity integral theorem, is derived from E_μY=1 in the normalized
entry. Infinite families and zero weights are allowed. No biased E[Y], second
moment or SFinite assumption on the biased joint law is introduced.
The general density/integrability identities reuse Mathlib's `lintegral_tsum`,
`integral_sum_measure`, `integral_map`, `ae_lt_top`, and Bochner withDensity
integral theorem (pinned Mathlib 2657306608); there is no duplicate integration
infrastructure. LocalBias's subject level gains no direct files; homogeneous
laws and moments have their own semantic directory. Generic deterministic
observations remain outside the local-bias namespace and dependency owner.

**Remaining, not certified by these one-step results:** lift the constant
conditional family/index law along the actual random distinguished parents to
the full product path law, identify actual `spineLogIncrement` and
`spineFamilyWeight` scores with it, and feed their derived iid and moments
into `uniformIntegrable_totalWeight_of_negative_spineMean`. The original-law
signed formula here does not yet identify the mean of that actual increment
sequence. The converse, weighted nondegeneracy boundary, Kyprianou Theorem 9,
and the non-mean-preserving stopping-line zero-limit corollary remain open.
No thesis source/PDF is changed, and no full Biggins iff is claimed.

Verification for this increment: `python3 scripts/check.py --public-api
--output-dir .lake/homogeneous-spine-final` passed all 12,133 production jobs,
170 required Lean regressions, reviewed axioms, import boundaries and native
Mathlib style checks. Wall time 264.62 s; child CPU 462.76 s; production build
36.20 s and required regressions 189.19 s. The independent advisory run
`python3 scripts/check.py --scope literature --output-dir
.lake/homogeneous-spine-literature` passed all 10 literature proof regressions
in 56.84 s. Toolchain v4.36.0-rc2, Mathlib 2657306608. After the full run,
the registry's pre-existing JSON entry order was restored; parsed registry
contents were checked equal to those validated (only key order changed).


## Actual homogeneous spinal iid law and raw-law criterion (2026-12-02)

This increment closes the product-law and sufficient-direction obligations
listed in the preceding section. `Homogeneous/PathLaw` proves that the actual
successive spinal family/index observations have the native iid product of
`familyChildKernel (const μ) (ofFamilyDensity r) s`. The observation is read
from generation n+1 alone: its unique distinguished child identifies its
parent, its whole sibling family and its selected slot. No independent spinal
sequence or probability law is assumed or constructed as an alternative.
The root law and each next-step law are identified from native generations;
`Kernel.map_eq_trajMeasure` identifies the entire path law. The new
`Kernel.trajMeasure_const` reduces history-independent trajectories to native
`Measure.infinitePi`, via Mathlib's projective-limit uniqueness and singleton
initial-product identity. It does not implement a new extension theorem.

`Homogeneous/Observation` proves the actual family weight and actual
log-prefix increment equal the total-density and selected-log-density scores
of that very same observed pair, simultaneously at all generations. The
proof uses the existing positive finite prefix support, the existing
log-increment identity, and the realized distinguished ray. It also gives
their complete **joint** iid score law and the log-increment marginal law;
it never asserts independence of the two scores within one generation.
The domain is all original states, without positivity of every child weight.
`Homogeneous/Convergence/LogSlope` applies Mathlib's SLLN through that actual increment law
and the original-law mean identity. Its only moment is
E_μ Σᵢ rᵢ |log rᵢ| < ∞, with no sign or family-log-moment condition.

`Homogeneous/Convergence/UniformIntegrability` now exposes the sufficient criterion with
only original-law inputs: measurable coordinate densities, support at present
children, E_μY=1, E_μΣᵢrᵢ|log rᵢ|<∞, E_μΣᵢrᵢlog rᵢ<0, and
E_μ[Y log⁺Y]<∞. It derives a usable child-index default from normalization;
no nonempty index assumption is added. All actual spinal law and moment
premises are proved and the result calls the existing general local-bias
negative-slope/immigration UI theorem. The required regression derives
E_P[limsup W_n]=1 through the existing RN/UI equivalences. Arbitrary measurable
states and countably infinite families are allowed; neither additive motion,
a supercritical offspring-count condition, biased first moment of Y, offspring
second moment nor assumed UI is supplied. This is the finite-weighted-first-
moment sufficient implication in Lyons, corrected author version of 20 April
2012, (3)–(4), p. 4 and (iv) ⇒ (iii), p. 5,
https://rdlyons.pages.iu.edu/pdf/biggins3.pdf.

`Homogeneous/Convergence/Degeneracy` also closes the **strict-positive** log-mean case:
with the same finite weighted absolute log moment, positive raw mean implies
actual R_n→∞ under the biased law, and the existing address-growth/RN theorem
gives limsup W_n=0 almost surely under the original law. No family log moment
is used. This corresponds to the strict case in Lyons (4), (5), (7), p. 4.
It does not cover zero drift or infinite family log moment. A zero-drift
necessity theorem in the general weighted setting must account for the
single-positive-weight-one degeneracy; physical branching count alone does
not exclude that case. No full Biggins iff or Kyprianou Theorem 9 is claimed.
The non-mean-preserving increasing-line zero-limit theorem is also still open.
No global UI premise was inserted to bypass any of those obligations.

The original unique-child support argument was extracted from
`LocalBias/StateChain/Generation` into the complete reusable generation
support/projection results in `LocalBias/Tree/Generation`. The old state-path
projection now calls that shared theorem, and its two old private normal-
family helpers were removed there. Their single private owner is now the
new generation module. The recovered source proof already retained in
`LiteratureProofTest/Shi2015/StatePath` is unchanged; the extraction does not
replace Shi's argument by a different proof strategy. Deterministic population
observations remain under `Spine/Tree/Observation`; probability-law assertions
remain under `LocalBias/Tree` and `LocalBias/Homogeneous`.

The law-level SLLN adapter belongs to `Probability.Sequence.IID.StrongLaw`,
namespace `ProbabilityTheory.HasLaw`, independently of branching. It works
for a Banach codomain with its Borel measurable space, retaining exactly
Mathlib's Borel-space hypothesis without adding second countability, and
requires no supplied probability instance on the observed sample space.
It derives canonical coordinate integrability by native `HasLaw.integrable`.
All proofs use Mathlib's `HasLaw`, `IdentDistrib`, SLLN, Bochner map integrals
and native product independence. The reviewed directories have respectively
4 direct IID files, 7 homogeneous files, 4 local-bias tree files and 3 tree-
observation files. None exceeds the directory review threshold. The only new
same-file asymptotic comparison helper is private in `Homogeneous/Convergence/Degeneracy`;
no reusable theorem is hidden in `Lemmas/`, and no compatibility alias is added.

Validation for the product-law increment: full `scripts/check.py --public-api
--output-dir .lake/homogeneous-spine-iid-final` passed 12,147 production jobs,
170 required Lean regressions, axioms, import boundaries and native Mathlib
style. Total wall 233.99 s; child CPU 400.55 s; build 22.28 s and required
regressions 171.83 s. Independent advisory `scripts/check.py --scope literature
--output-dir .lake/homogeneous-spine-iid-literature` passed all 10 literature
proof regressions in 47.65 s. Toolchain v4.36.0-rc2, Mathlib 2657306608.
No thesis source/PDF, dependency pin or main branch was modified.


## Critical zero-mean converse with only a first moment (2026-12-02)

The critical case in Lyons, *A Simple Path to Biggins' Martingale Convergence
for Branching Random Walk* (1997), corrected author version of 20 April 2012,
p. 4 following (7), uses centered random-walk oscillation. Pinned Mathlib
2657306608 and the owned random-walk modules were searched for first-moment
oscillation/Chung–Fuchs results; no matching result was found. Native strong
laws alone do not exclude sublinear divergence. The external
Deicyde/atlas-lean commit 035e1808ca0c8983682b74153a02628d616d77ce contains
`MathlibExt/Probability/RandomWalkDichotomy.lean`; its classification does
not supply the centered first-moment exclusion of one-sided drift. No external
code or dependency was copied. A finite-variance CLT would strengthen the
hypotheses and was not substituted.

The new independent owners are:

* `BranchProc/Probability/MeasureTheory/IdentDistrib`: on a finite measure space,
  equally distributed real f,g with integrable difference satisfy
  E(f−g)=0, even if neither mean exists. Common clipping is 1-Lipschitz,
  so native dominated convergence uses |f−g|. Finiteness is retained:
  under Lebesgue measure, indicators of (−∞,0] and (−∞,1] have the same
  infinite marginal masses but an integrable difference of mean −1.
* `RandomWalk/Fluctuation/Reflection/Stationary`: a finite nonnegative
  stationary Lindley height with independent centered integrable innovation
  forces that innovation to vanish. In M=max(0,X+M'), the difference is
  dominated by |X|. Equal laws give E(M−M')=0; comparison with X forces
  M=X+M'. Put U=exp(−M') and E=exp(−X). Native independent-product
  integration derives integrability of E from integrability of EU and U>0;
  it does not assume an exponential moment. Stationarity gives E[E]=1.
  The nonnegative defect exp(−X)−1+X then has mean zero, and strictness of
  exp(x)≥1+x forces X=0. Stationary heights need no first moment.
  The recursion's reference is Andersen–Asmussen–Glynn–Pihlsgård,
  *Lévy Processes with Two-Sided Reflection*, LNM 2149 (2015), §2,
  DOI 10.1007/978-3-319-23138-9_2; the argument above is our auxiliary proof.
* `RandomWalk/Fluctuation/Oscillation`: the event that all partial sums
  are bounded above is measurable in every tail sigma algebra: deleting
  a finite prefix changes neither boundedness nor unboundedness. Native
  Kolmogorov zero-one reduces it to probability zero or one. In the latter
  case the all-time maximum and the future all-time maximum are finite,
  identically distributed and solve the stationary recursion. Native product
  independence makes the first increment independent of the future path;
  the preceding obstruction excludes probability one. The public native
  `HasLaw` entry transports this proof to arbitrary realizations. Canonical
  product-law proof support and the finite-prefix arithmetic are private.

`Homogeneous/Convergence/Degeneracy.ae_limsup_totalWeight_eq_zero_of_zero_homogeneous_logMean`
now uses the already proved actual spinal iid law and the raw-law moment
formulas. Its inputs are a probability offspring law μ, measurable coordinate
weights supported at existing children, E_μΣrᵢ=1,
0<E_μΣrᵢ|log rᵢ|<∞, and E_μΣrᵢ log rᵢ=0. Countably infinite families,
zero weights and arbitrary measurable states are allowed. The moment's
nonzero condition is exactly nonzero selected logarithmic innovation under
the existing biased joint law. No family LlogL moment, spinal variance,
additive motion, assumed UI, actual iid premise or extra probability law is
supplied. Unbounded partial log sums telescope to log R_n; finite prefixes
cannot produce unboundedness, so limsup R_n=∞. The existing address-growth/RN
result gives limsup W_n=0 under the **original** tree measure.

Nondegeneracy is not silently inferred from physical branching. A deterministic
single-child family of weight 1 has X=0 and W_n=1 for every n. The required
regression proves this exact totalWeight identity. Even adding physical
zero-weight children does not change it. In Lyons' exponential source weights,
every existing child has positive weight; a zero logarithmic increment then
forces each such weight to be 1, so normalization forces mean offspring count
1, incompatible with the source's supercritical count. That source-specific
exclusion has not yet been formalized as a separate corollary. The weighted
theorem keeps the weaker exact nondegeneracy condition visible. Some zero-
increment models can nevertheless have zero terminal mass (critical random
unit-weight reproduction); the new theorem does not assert an iff there.

All complete reusable results are outside Lemmas. Same-file support is private;
there is one oscillation proof and one existing tagged-tree construction.
No reference-specialized proof was replaced, so no duplicate literature proof
was introduced. No old alias, dependency pin, thesis source/PDF or main branch
was changed. Still open: the infinite-family-log-moment converse, the complete
source iff/Theorem 9, and the non-mean-preserving optional-line zero-limit
identification. The critical result is not presented as any of those.

Validation: `python3 scripts/check.py --public-api --output-dir
.lake/critical-spine-final` passed all 12,153 production tasks, 170 required
Lean regressions, reviewed axioms (40 declarations in HomogeneousSpine),
import boundaries and native Mathlib style. Wall 221.03 s; child CPU 374.99 s;
incremental production build 6.10 s and regressions 172.45 s. Toolchain
v4.36.0-rc2, Mathlib 2657306608. The verification report records the baseline
commit and dirty working tree, as the tested code was not yet committed.
Independent advisory `python3 scripts/check.py --scope literature --output-dir
.lake/critical-spine-literature` passed all 10 preserved literature proofs
in 43.32 s. No theorem source or dependency changed after the complete checks;
only this validation record and the concise status descriptions were finalized.


## Infinite family log moment and non-mean-preserving line zero limits (2026-12-02)

Lyons, *A Simple Path to Biggins' Martingale Convergence for Branching Random
Walk*, corrected 20 April 2012, p. 4 following (7), uses second Borel–Cantelli
for the actual successive biased family weights. The original and biased
moments are related by the already proved joint family/index kernel:
E_bias log⁺Y = E_μ[Y log⁺Y], Y=Σᵢrᵢ. The existing actual full-family path law
supplies independence across generations. No extra independence assumption
is made between a family and its selected increment in the same generation,
or between prefix and amplitude in the new deterministic growth comparison.

The raw-law entry
`ae_limsup_totalWeight_eq_zero_of_infinite_homogeneous_logMoment` now assumes
only probability μ, measurable densities with existing-child support,
E_μΣrᵢ=1, E_μΣrᵢ(log rᵢ)⁻<∞, and E_μ[Y log⁺Y]=∞. It derives zero original
density limit. This is stronger than a finite absolute log-moment/negative-
drift entry: the positive selected log moment may be infinite, and no mean
or drift sign is supplied. Native SLLN for min(X,0) gives a deterministic
finite linear lower bound on log R_n. For every c>0, the infinite family
log moment gives log⁺Y_n>cn infinitely often; choose c to exceed the finite
decay rate. The products R_nY_n then have infinite limsup and the existing
actual family/address domination and RN singularity criterion apply.
The case with infinite selected negative log moment remains outside this
entry: there is no linear lower bound provided by this argument, and its
removal or necessity has not been asserted. Lyons' corrected p. 2 remark
also separates this infinite projected-moment boundary in the necessity proof.

The native-tool audit found `measure_limsup_eq_one` in Mathlib's
`BranchProc/Probability/BorelCantelli` and the finite-moment upper tail-sum bound in
`BranchProc/Probability/StrongLaw`. The missing opposite bound is now
`BranchProc.MeasureTheory.lintegral_ofReal_le_mul_tsum_tail`, valid for arbitrary
measures: count the integers n<f/c to bound f⁺ by c times their count,
then use native Tonelli and indicator integrals. Its infinite-integral
consequence supplies the divergent tail sum. `HasLaw` transports the native
product-coordinate Borel–Cantelli conclusion without requiring a probability
instance or pointwise measurability on the realization space. The new
negative-part SLLN adapter uses the old native-law strong-law adapter, not
another proof of SLLN.

Biggins–Kyprianou, *Measure change in multitype branching* (2004),
Theorem 6.1 and Lemma 6.2, p. 557; Lemma 14.3 and §14.2, p. 579,
DOI 10.1239/aap/1086957585, were checked against the author PDF. Theorem 6.1
explicitly assumes simple optional lines and expected-mass preservation.
The new zero-limit result extends its first conditional-Fatou comparison:

1. For a generation-observable random line, the normalized frozen-mass
   martingale is L¹ bounded; its limit dominates full line mass. Native
   conditional Fatou gives E[W_L | F_n] ≤ W_(L∧n) without expected-mass
   preservation. The old equality version retains its explicit mean-one
   premise. No UI was substituted for that premise.
2. The existing mass process on increasing optional lines is a nonnegative
   supermartingale, so it has a finite a.s. limit V with an integrable
   bound derived by Fatou from E W_Lj≤1. Conditional Fatou is generalized
   in its existing owner to allow a convergent upper envelope instead of
   requiring convergence of the conditional expectations themselves.
3. Fixed-generation cut approximation gives E[V|F_n]≤W_n. The canonical
   generations generate all path information, so native Lévy upward
   convergence and W_n→0 imply V=0. The existing per-node weighted escape
   theorem supplies cut approximation. Every a.s. premise here uses the
   **original** state path law, not the biased spine law.

The zero-limit entries require optionality, generation-observable membership,
pointwise ancestral increase, and either explicit cut approximation or
per-node weighted escape. They do not require dissection, finite offspring,
mean preservation, line-indexed UI or ordinary-generation UI. We do not claim
to have removed generation observability for arbitrary optional lines;
that is a limitation of this established conditional projection argument,
not a claimed mathematical counterexample to a broader theorem. Harmonic
biases instantiate the same general local-bias owner directly. There is no
second harmonic zero-limit proof.

Escape cannot simply be deleted: the stationary root line is optional,
simple and increasing but has mass 1 at every index, including in models
whose ordinary density limit is zero. The regression proves its exact
root-line mass identity. A second regression instantiates the zero-limit
entry at the empty line, whose expected mass is zero, checking that no
mean-preservation premise entered silently.

Ownership review: the three peer deterministic exponential rate comparisons
are now `BranchProc/Analysis/Asymptotics/Sequence/Exponential/{Sum,Series,Growth}`. All
imports, including the preserved literature caller, use the new paths; names
and old proof bodies are unchanged, and no path alias is kept. This leaves
eight direct files at Sequence rather than eleven. The IID, general integral-moment,
homogeneous and line-limit owners have respectively five, two, seven and
five direct files. The tail-counting integral bound belongs to the general
BranchProc/MeasureTheory/Integral/Moments owner because no probability or finiteness
assumption on the measure is used. All complete reusable results remain outside Lemmas;
single-file assembly helpers remain private. The existing native Lévy
upward adapter in ConditionalExpectation/Interchange is exposed and reused,
not reimplemented in the line module. No thesis/PDF, dependency or main
branch changes are part of this increment.

Remaining source obligations: source-specific exclusion of the degenerate
unit-selected-weight case, a complete source-model iff including its
nonextinction equivalence/Theorem 9 instantiation, and any extension beyond
the stated simple-line zero-limit interface. Infinite selected negative
moment cases require separate investigation; no assertion is made there.

Validation for this increment: `python3 scripts/check.py --public-api
--output-dir .lake/infinite-family-line-final` passed all 12,159 production
tasks and 170 required Lean regressions, the complete reviewed axiom audit,
import boundaries and native Mathlib style. Total wall 250.66 s and child
CPU 423.49 s; production build 42.28 s, regressions 171.95 s. Toolchain
v4.36.0-rc2, Mathlib 2657306608. No source was edited during the full checks;
only this validation record and a stale prose status were finalized afterward.
Independent advisory `python3 scripts/check.py --scope literature --output-dir
.lake/infinite-family-line-literature` passed all 10 preserved literature
proofs in 64.36 s, including the caller whose exponential-sum import moved.

Final ownership validation: the tail integral tool was moved to
`BranchProc/MeasureTheory/Integral/Moments/TailSum.lean`, with no old-path alias.
`python3 scripts/check.py --public-api --output-dir
.lake/infinite-family-line-owner-final` again passed all 12,159 production
tasks, 170 required regressions, axioms, import boundaries and native style.
Wall 234.47 s, child CPU 417.21 s; the incremental build
was 5.44 s and regressions 192.77 s. The final advisory literature run
`.lake/infinite-family-line-owner-literature` passed all 10 proofs in 63.96 s.
The source matches this final run; only validation prose was added afterward.
