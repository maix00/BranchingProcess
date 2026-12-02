# Conditioned-walk survival normalizer: source and remaining proof

Audit date: 2026-12-03. Source baseline: `59727f737`; pinned Mathlib:
`26573066084e6e2aa8526ea358bc43b66d96f970`.
The survival asymptotic remains open. The subsequent bounded implementation
adds the formal ordinary generating-function identity described below; it does
not claim an analytic or Tauberian conclusion.

## Object and exact source statement

Let the original iid increment law be ν, set S₀ = 0, and write

\[
 C_n=\{S_1\ge0,\ldots,S_n\ge0\},\qquad
 q_n=\mathbb P_\nu(C_n),\qquad
 T_1=\inf\{j\ge1:S_j<0\}.
\]

Then qₙ = Pν(T₁ > n). This is the normalizer under the **original** law;
under the finite-horizon law conditioned on Cₙ, that event has probability one.
The strict descending time corresponds to nonnegative survival. Replacing
`< 0` by `≤ 0` changes the object when sums can be zero.

The published reference is Caravenna–Chaumont, *Invariance principles for
random walks conditioned to stay positive*, Ann. Inst. H. Poincaré Probab.
Statist. 44(1) (2008), 170–190, DOI 10.1214/07-AIHP119,
[Lemma 2.1, (2.1)–(2.3), p. 175](https://chaumont.pages.math.cnrs.fr/rpdfiles/carcha.pdf).
Its hypothesis is uncentered attraction Sₙ/aₙ ⇒ Y₁, where Y is stable of
index α ∈ (0,2] and ρ = P(Y₁ ≥ 0) ∈ (0,1). Put β := 1 − ρ.
For the strict descending ladder process (Tₖ,Hₖ), it obtains normings b,c with

\[
 b\in RV_{1/\beta},\quad c=a\circ b\in RV_{1/(\alpha\beta)},\qquad
 V(x):=\sum_{k\ge0}\mathbb P(H_k\le x)\sim C_1c^{-1}(x),\quad
 q_n\sim\frac{C_2}{b^{-1}(n)},\quad C_1,C_2>0.
\]

The inverses here are the source's compatible monotone normings, not
independently chosen scales. In particular q is regularly varying with index
−β = ρ − 1. This regular-variation statement, its calibrated equivalent above,
and the joint normalization qₙV(aₙ) are distinct obligations. Merely proving
regular variation of index −1/2 must not be reported as proving an equivalent
with a fixed multiple of n⁻¹ᐟ². A polynomial lower bound is weaker still.
Finite-horizon meander convergence, source (3.3), is also a separate statement.

## Source proof and conventions that must survive translation

Lemma 2.1 first uses attraction of the ladder pair: T₁ has positive-stable
index β, and H₁ has index αβ. Its proof cites joint ladder-variable results
and then renewal/tail Tauberian theorems (Bingham–Goldie–Teugels §§8.2, 8.8;
Feller Vol. II §XIII.6). At αβ = 1 the height limit is the unit point mass,
not a nondegenerate stable law. This includes the Gaussian case α = 2,
ρ = 1/2; excluding this endpoint would discard the finite-variance application.

A precise cited ladder source is Doney, *Spitzer's condition and ladder
variables in random walks*, Probab. Theory Relat. Fields 101 (1995),
577–580, DOI 10.1007/BF01202785,
[Theorems 1–2, pp. 578–579](https://link.springer.com/content/pdf/10.1007/BF01202785.pdf).
Theorem 2 concerns strict **ascending** times; apply it to the reflected walk
for descending times and check the zero-event convention. Its displayed
non-lattice/lattice-span-one convention must be handled by the appropriate
version or rescaling, not added to a general iid public interface as a new
aperiodicity assumption. Its norming letters differ from those in Lemma 2.1.
Theorem 1 identifies pointwise and Cesàro sign limits; the implication from
Spitzer's condition to ladder-time attraction is an additional fluctuation
result, not a consequence of the CLT alone.

## Existing owners and their actual conclusions

Paths below are relative to the library root. Unless qualified otherwise,
random-walk modules belong to `ProbabilityTheory.RandomWalk`.

| Existing owner | Available result and boundary |
| --- | --- |
| `Probability/Process/RandomWalk/Fluctuation/FiniteVarianceSignLimit.lean` | `tendsto_positivePartialSumProbability_half`, `tendsto_nonnegativePartialSumProbability_half` and the Cesàro strict-sign version, from centered positive finite variance. These give sign limits, not survival rates. |
| `Fluctuation/Ladder/Descending/LocalTime.lean` under the same random-walk path | `measure_survival_eq_firstDescendingLadderTime_gt` identifies the exact survival event and first strict descending time. |
| `Fluctuation/Ladder/Descending/FiniteVariance.lean` | `measure_firstDescendingLadderTime_eq_top_zero_of_centeredSecondMoment` gives a.s. finite T₁. The unit-variance survival-to-zero result is also proved; neither gives a rate. |
| `Fluctuation/Ladder/Descending/StableAttraction.lean` | `firstDescendingLadderTimeTailReal_regularVariation_of_stableAttraction` proves tail regular variation **assuming attraction of the law of T₁ itself** and a.s. finiteness. Its attraction input is not an assumption on ν. |
| `Probability/Distributions/Stable/Attraction/NormingRatios/Tauberian.lean` | Native stable-attraction tail tools already include `IsInDomainOfAttractionAlong.tendsto_twoSidedTail_div_cosineDefect`. Reuse these for tail normalization once ladder attraction is proved; do not rebuild stable tail analysis. |
| `Analysis/Asymptotics/RegularVariation/{AsymptoticInverse,MonotoneDensity}.lean` | Inverse-scale transfer and continuous monotone-density tools exist. They are not a discrete power-series Karamata theorem. |
| `Fluctuation/SparreAndersen/Survival/Recurrence.lean` | `measureReal_nonnegative_endpoint_recurrence` is a finite coefficient recurrence. Its formal generating-function consequence is now proved in the sibling `GeneratingFunction.lean`; analytic evaluation and coefficient asymptotics remain open. |
| `Fluctuation/Ladder/Descending/RenewalFunction.lean` | V is defined as an ENNReal sum, with measurability, monotonicity and counting identities. Finiteness, renewal asymptotics and killed-walk harmonicity are not established by those definitions. |
| `Probability/Process/RandomWalk/Kernel/Markov/Stopping.lean` and `Probability/Sequence/IID/Blocks/StoppingTime.lean` | Native strong Markov/fresh-block tools already exist, without moments. Reuse them for ladder regeneration. |
| `Probability/Process/RandomWalk/FunctionalLimit/Conditioned/Meander/FiniteVariance.lean` | `tendstoInDistribution_survivalConditionedPath_meander_of_centeredSecondMoment` is proved. It does not provide the missing normalizer or the infinite-horizon V-transform. |

The ladder-time real-valued map sends infinity to zero. Tail transport is
therefore used only after a.s. finiteness. Likewise, replacing an extended
ladder stopping time by `untopD 0` does not automatically give a stopping time:
the infinity event need not be observable at time zero. Establish prefix
stopping measurability and use finite-cell/truncation arguments with the existing
native interfaces. Do not introduce a second filtration or restart construction.

## Minimal remaining proof chain and stopping point

1. **First missing mathematical bridge:** derive attraction of the first
   strict descending ladder-time law from original iid increment assumptions.
   In the finite-variance case the sign limit and a.s. finiteness are already
   available; the Spitzer/ladder-attraction step is not. In the general stable
   case derive the needed sign and oscillation/finiteness facts as well.
   Follow the cited fluctuation/ladder proof, checking strict versus weak
   conventions, rather than assuming the desired ladder-law attraction.
2. Apply the existing ladder tail theorem at index β ∈ (0,1), then transfer
   the real tail back to integer qₙ using the existing exact event identity.
   This closes regular variation only after step 1. To obtain source (2.3)
   with the *same* norming b, also identify its tail constant and inverse scale,
   reusing the existing stable-tail and regular-variation owners.
3. Only for the full Lemma 2.1/joint conditioning normalization, add the
   height/renewal branch, its αβ = 1 relative-stability case and compatible
   c = a ∘ b. Do not make the entire height theory a prerequisite for the
   time-tail-only result. A full infinite-horizon conditioned-walk interface
   additionally needs finite positive V and its killed-kernel harmonicity.

A natural weaker eventual interface is a sign/Spitzer-condition theorem, with
finite variance and stable attraction derived as applications. This remains a
prospective interface. The finite recurrence now gives the **formal** identity

\[
 \sum_{n\ge0}q_nX^n
 =\exp\left(\sum_{n\ge1}\frac{\mathbb P(S_n\ge0)}n X^n\right).
\]

`ProbabilityTheory.RandomWalk.nonnegativeSurvival_generatingFunction` in
`Probability/Process/RandomWalk/Fluctuation/SparreAndersen/Survival/GeneratingFunction.lean`
proves this for every probability increment law, with nonnegative inequalities
on both sides, no moments and no lattice restrictions. It follows the existing
finite coefficient proof of Bauer–Godrèche–Luck (1999), (2.1)–(2.2), Appendix A
(A.7)–(A.8), DOI 10.1023/A:1004636216365. The universal coefficient-to-exponential
step is `PowerSeries.mk_eq_exp_subst_of_convolution` in
`Algebra/PowerSeries/Exponential.lean`, over any characteristic-zero field.
Formal differential uniqueness only requires an additively torsion-free
commutative semiring; exponential substitution uses a commutative rational
algebra. Both reuse native Mathlib power series and the chain rule.
The probability specialization reuses the finite recurrence: with Q = ∑qₙXⁿ
and H = ∑ₙ≥₁pₙXⁿ/n it gives Q′ = QH′, Q(0) = 1 and H(0) = 0.
Native exponential substitution solves that equation; formal coefficient
induction proves uniqueness. There is no second composition proof or replacement
of the ladder model.

**Remaining:** the equality is in native `PowerSeries`, not an equality of real
`tsum` values at 0 ≤ z < 1. Convergence/evaluation and the discrete Tauberian
implication are not proved by formal substitution. Searches of the pinned
Mathlib and owned sources found no matching public Wiener–Hopf/ladder-attraction
or discrete power-series Tauberian entry directly closing step 1. No new
Tauberian, height/renewal or survival-asymptotic framework is started this round.
The closed Mogulskii path-class rates do not supply this half-line normalizer:
its path starts on the boundary and the required polynomial normalization is
not the positive-energy two-sided small-deviation rate already proved.

**Stopping point:** the formal generating-function bridge is complete, but
step 1 and the calibrated asymptotic are not closed. No target conclusion is moved
into a hypothesis and no new parallel API is introduced. Future reusable ladder
results belong under `RandomWalk/Fluctuation/Ladder`; conditioned-law applications
reuse that owner. Any generic Tauberian result belongs in analysis. Single-file
support remains private; only nonreusable cross-file support belongs in the
owner's single `Lemmas` grouping. The reusable algebraic bridge stays outside
`Lemmas`; the probability entry stays beside the recurrence. No new probability-law definitions are added.

## Verification scope

The initial audit-only commit `85c06632` passed the prose-only check with an
empty build plan. That result does not certify the subsequent Lean addition.
The implementation regression
`BranchingProcessTest/Probability/RandomWalk/SurvivalGeneratingFunction.lean`
checks all-zero increments (atoms at zero must survive) and a signed rational
coefficient example; it audits all four new public declarations against the
shared axiom registry. Full required verification is run for the public addition.
Thesis sources, PDFs, dependency pins and main remain unchanged.

Final required command:
`python3 scripts/check.py --scope full --output-dir .lake/survival-generating-function-final-required`.
All six steps returned exit 0: 67 tooling tests, the full 12,399-task build,
visualizer validation, all 187 Lean regressions and their axiom audits, import
boundaries, and Mathlib style checks on 1,974 production modules. The earlier
`.lake/survival-generating-function-required` attempt failed after a signature
change during its run left the new natural-coefficient test reading the old
compiled interface. The affected modules were rebuilt, the regression passed,
and the entire required command above was rerun on the final Lean sources;
no heartbeat limit or mathematical assumption was increased.

Independent advisory command:
`python3 scripts/check.py --scope literature --output-dir .lake/survival-generating-function-literature`
returned exit 0 for all 17 registered literature-proof entries. This does not
claim a new analytic generating-function or ladder-attraction proof.
