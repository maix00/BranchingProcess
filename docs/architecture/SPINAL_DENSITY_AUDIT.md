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
owner in `Probability/BranchingProcess/State/StrongBranching.lean`.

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

The removed public `Probability/Kernel/IonescuTulcea/PartialTraj.lean`
wrapper is not restored. A private proof step specializes the native
composition identities to the existing branching generation kernel.
The removed generic countable-evaluation/unique-value interfaces are not
restored either. No dependency revision is changed.

## Ownership and visibility

- `Tree/Density/Weight.lean`: public mathematical ancestral and total weights,
  their measurability, and the endpoint/root telescoping identity.
- `Tree/Density/FiniteGeneration.lean`: principal arbitrary-depth and
  complete-tree marginal results, including normalization.
- `Tree/Density/Conditional.lean`: principal conditional spine-location
  identities, for both tagged events and their actual address observation.
- `Tree/Observation/Path.lean`: reusable state, address, and ray observations;
  these complete constructions remain outside `Lemmas/`.
- `LocalBias/Lemmas/`: the single tagged-generation assembly and fixed-address
  induction for arbitrary local family bias. The former harmonic-only
  `Tree/Density/Lemmas/` files are removed. Harmonic density entries now
  specialize `LocalBias/Density/Basic`, with no second probability induction.
- `Tree/Lemmas/Generation.lean`: shared construction-specific tagged-generation
  support for the state-path and tree-density proofs; renamed from
  `Tree/Lemmas/PathLaw.lean` to reflect its actual scope, with no compatibility
  alias.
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
`MeasureTheory/Measure/Decomposition/DensityRatio.lean`, namespace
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
transport needs no finiteness and belongs in `MeasureTheory/Measure/WithDensity`.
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
