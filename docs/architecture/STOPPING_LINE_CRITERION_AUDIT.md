# Stopping-line converse and the life-observation boundary

Subsequent automatic positive-weight survival reduction (now proved) and strengthened iff:
[POSITIVE_WEIGHT_SURVIVAL_AUDIT.md](POSITIVE_WEIGHT_SURVIVAL_AUDIT.md). The
raw-survival obligation below records the initial submission scope.

Scope: 2026-12-02, subsequent to `c402eef4`. Thesis sources, PDFs, dependency
pins and main remain unchanged. This supersedes the converse and information
obligations recorded in the earlier homogeneous-criterion audit.

## Source and exact interpretation

A. E. Kyprianou, *Martingale convergence and the stopped branching random
walk* (2000), §2, pp. 408–409; Theorem 9, pp. 414–415,
DOI 10.1007/s004409900036,
https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/K2000.pdf.
The original model has supercritical iid reproduction, a.s. finite families,
strictly positive additive weights on every present child, and finite weighted
projected first moment. Lines increase, dissect realized generations a.s.,
and tend to infinity. Theorem 9's converse uses nontriviality of the limiting
martingale. Nonnegativity alone cannot supply that: the zero martingale is a
counterexample to that inference.

The text's `G_u=σ(Ω_v:v≤u)` is inclusive; the deterministic-line past excludes
the life coordinates at the line itself and its descendants. What `Ω_v`
observes must therefore be fixed before comparing this with the existing
optional-line definition. In particular a node's inherited state and its own
complete reproduction are different observations.

## Exact observation bridge, without a new stopping-line definition

`Tree.ancestralStateInformation_eq_ancestralPast_sup` proves, for any native
measurable record maps `R_v`, with no probability law,

```
initial ∨ σ(R_v : v≤u)
  = (initial ∨ σ(R_v : v<u)) ∨ σ(R_u).
```

`IsRandomLine.isOptionalLine_of_ancestralState_mem` composes the existing
information-inclusion and ancestral optionality proofs. Inclusive ancestral
**birth-observable states** yield the same existing optional-line predicate.
It does not apply to a record revealing the node's own reproduction unless
that record is already birth observable.

The canonical state observation bridge additionally proves

```
offspringStates u is measurable in piLE(|u|+1),
initial ∨ σ(offspringStates v : v≤u) ≤ piLE(|u|+1).
```

Inherited `stateAt u` remains observable from strict ancestors' reproduction,
as already proved. There is no global shift of the branching process's time
index: the two observations occur at different generations. A noninjective
update or an observation that forgets life marks does not automatically
preserve sigma algebras; the existing measurable re-encoding equality applies
only when its stated information-preservation hypotheses hold.

### Checked counterexample to the unconditional information implication

`Tree.exists_ancestral_life_line_not_optional` uses the native product sample
space `ω:ℕ→Bool` and a unary tree. The life record at depth `n` is `ω n`.
Choose the singleton line at depth one if `ω 1=true`, and at depth two
otherwise. It is a measurable random line, covers every infinite ray, and its
membership is measurable in inclusive ancestral life information. At the
deterministic cut at depth one the line past is just `σ(ω 0)`. The event that
the random line precedes this cut is `{ω 1=true}`, which is not measurable in
that sigma algebra: two sequences agreeing at zero and differing at one
prove this by the native comap definition.

Thus replacing birth information by own-life information in the optionality
bridge is false even for a ray-covering line. The coordinate space can carry
an iid Boolean product law; the nonmeasurability assertion itself requires no
probability premise. This is not presented as a counterexample to the original
supercritical Theorem 9. It prevents a misleading blanket identification of
its life convention with the canonical state observation interface. Applying
the general theorem requires the actual optionality/birth-information
condition, rather than merely renaming `G_u`.

## Nonzero mass and the necessary direction

The deterministic existing mass owner proves
`mass_ne_zero_of_meets_weightedRay`: if every ancestral product on a ray is
nonzero and the line meets it, then line mass is nonzero. The proof uses a
single term of the existing nonnegative line sum; there is no independent
population, expectation, optionality or moment hypothesis.

`StoppingLine.homogeneous_moments_of_line_martingale_convergence` then uses:

* the actual homogeneous state-tree and canonical generation-path laws;
* unit expected local weight, support at existing children, finite selected
  negative log moment and nonzero weighted absolute log moment;
* positive original probability of an infinite ray of nonzero ancestral weights;
* original-law coverage of every realized ray by **one** specified line;
* native martingale status of the increasing optional-line masses and their
  `L¹` convergence to the ordinary generation limit.

The weighted-ray survival premise is stated as the negation of an a.s.
no-ray property. No measurability theorem for an uncountable existential
ray event is silently assumed.

The fixed-address support theorem, simultaneously over countable addresses,
places every positive-weight ray in the realized tree. Coverage therefore
forces nonzero line mass with positive probability. Line mass is finite a.s.
by the existing optional entrance bound. No unit expected line mass or global
UI is assumed. If the ordinary limit were zero, native Mathlib
`Martingale.eq_condExp_of_tendsto_eLpNorm` would identify each line mass with
the conditional expectation of zero, contradicting the derived nontriviality.
The existing homogeneous iff gives the family logarithmic moment and strict
negative log-factor drift. The necessary entry needs neither generation
observability nor a node-escape assumption.

## Combined equivalence and remaining source-model obligation

`exists_line_martingale_limit_iff_homogeneous_moments` combines this converse
with the existing generic sufficient line-convergence theorem and the actual
homogeneous sufficient UI theorem. For increasing generation-observable
covering optional lines with original-law weighted node escape and
positive-probability weighted-ray survival, it proves

```
exists ordinary a.s. limit U such that (W_Lj) is a native martingale
and W_Lj -> U in L¹
    iff
E_mu[Y log⁺Y] < infinity and E_mu Σ_i r_i log r_i < 0.
```

The ordinary representative is constructed by native martingale convergence
in the sufficient direction. Every line's unit mean and ordinary UI are
derived, not hypotheses. The conclusion refers to the ordinary generation
limit, not an arbitrary supplied terminal variable. No parallel line-limit
proof or old-name alias is maintained.

This conditional iff is complete. Automatic reduction from **raw physical
supercritical offspring count** to positive-probability weighted-ray survival
is not yet formalized here. It must use survival and positive weights, not
normalization alone; infinite families and zero weights require additional
care. In the source's locally finite positive-weight model, ordinary survival
and a realized infinite ray provide the input. A useful next reduction is a
bounded supercritical positive-child subfamily and the already proved UI
criterion, followed by the existing unique spine and absolute continuity.
No assertion is made that the displayed conditional iff has already verified
all of those raw source-model implications. Likewise the information
counterexample rules out an unconditional own-life-to-optional bridge.

## Ownership

Life-observation algebra stays under `Process/Tree/Line/Information`;
canonical state observations under `BranchingProcess/State/Observation`;
the complete information counterexample under `Tree/Line/Examples` with private
construction helpers; deterministic weighted-ray mass under the existing
`StoppingLine/Mass`; and the full moment criterion under `StoppingLine/Limit`.
There are eight direct peer files in the latter directory. No new foundational
life-space structure, second stopping-line definition or proof-support folder
is introduced. Existing source proofs are reused, with no independent source
proof removed.

## Verification

`python3 scripts/check.py --public-api --output-dir
.lake/line-criterion-complete` passed: 12,169 production build tasks, 170
required Lean regressions, 67 check-tooling tests, the central reviewed-axiom
check, import boundaries and native Mathlib style. The affected random-line
and weighted-escape regressions review 17 and 14 named declarations,
respectively, including all eight new public results. The canonical-state
regression composes the existing birth-state observation with the new generic
optionality bridge; the life-information counterexample is fully proved.

Full wall time: 460.42s; summed child CPU: 895.55s. Measured production build:
176.19s; required regressions: 248.08s. The changed foundational observation
imports required recompiling their reverse dependencies; dependency pins and
cache policy were unchanged. Existing build caches were retained.

The separate advisory command `python3 scripts/check.py --scope literature
--output-dir .lake/line-criterion-literature` passed all ten preserved proofs
in 158.81s. Toolchain: `leanprover/lean4:v4.36.0-rc2`; Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`. No source proof, axiom allowlist
policy or mathematical premise was changed to satisfy a check.
