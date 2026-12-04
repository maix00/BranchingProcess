# IID interfaces versus pinned Mathlib and 4.36.0

Audit at the mathematical checkpoint based on Core `4112e96ca92854b0c875906a2ed0234fc2fb70a9`.
The source tree contains **14 public IID modules and one internal Lemmas module**, not 14 new basic objects.
Independence/Iterate is reviewed separately below. Scope is every non-private named declaration,
including the probability instance; private helpers are implementation details.

## Dependency evidence

Pinned Mathlib: `26573066084e6e2aa8526ea358bc43b66d96f970` (Lean v4.36.0-rc2).
The isolated, unmerged Lean v4.36.0 candidate uses Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The following actual source files are byte-compared, not inferred from release notes:

| Mathlib source | Comparison | pinned SHA256 |
|---|---|---|
| `Probability/ProductMeasure.lean` | identical | `b21e00bf218b945b2f9322fdcad06da714476f73de3b539e459f0580c2f9472e` |
| `Probability/Independence/InfinitePi.lean` | identical | `ebb37d6bc7ee7034945967e8773dde5d57a898c4afbffc383b8c02715f2059f8` |
| `Probability/Independence/Basic.lean` | identical | `ca6ddf8b87f3135dc7a39a8ee5ccb45680b662e15792babaa478b89353dd568f` |
| `Probability/StrongLaw.lean` | identical | `62b835f324f8ddca0dca4d2eb3fc05f08325957f27bec7964cd04d3dce47ec7c` |
| `Probability/Process/Stopping.lean` | identical | `4e7fd58e424c4c953449b4fa7820ed471f98747bb0aa216aead9cb3d683cf011` |
| `Probability/HasLaw.lean` | identical | `7c8d6e2fc09e6d8a17148c1c32435a6826e6426f7127f16d76e1d964ad38ee2c` |
| `Probability/Independence/CharacteristicFunction.lean` | identical | `e01b672726565df388336169f15ef34518936133a3f527ee03dfb72df2cca331` |
| `Probability/BorelCantelli.lean` | identical | `860740c97a0ea64d935b61c8670a2efd4ff3bd5001bd142cd6e52d03f12db711` |
| `Probability/Distributions/Geometric.lean` | identical | `9f1f4108b32c984cb1c50e14a6faf28a3b98006dbd87a25bc82b64ef05e79b7c` |

Both revisions already provide `Measure.infinitePi`, `Measure.infinitePi_map_eval`,
`Measure.map_infinitePi_infinitePi_of_inj`, `iIndepFun_infinitePi`,
`iIndepFun.hasLaw_infinitePi`, `strong_law_ae`, `IsStoppingTime.measurableSpace`,
`measurable_stoppedValue`, and `iIndepFun.indepFun_set`. No library entry below is
claimed to implement a new product measure, a new SLLN, or a new geometric distribution.
The searched full Mathlib trees do not supply this library's complete stopped-IID-tail
factorization or regenerative joint-mark theorem under the same arbitrary measurable-space
hypotheses; native stopped-value measurability alone is not fresh-future independence.

## Completed direct reuse

Removed `BranchProc.ProbabilityTheory.iIndepFun.hasLaw_iidSequenceLaw` entirely;
no compatibility alias remains. Its three production callers (selected population
rank batches, terminal-left path law, and original-process continuous-corridor transport)
and two regression examples now call native `iIndepFun.hasLaw_infinitePi`.
The coordinatewise pushforward proof also now calls native `Measure.infinitePi_map_pi`
directly; its former independent-family/map reconstruction is deleted.

Native input is a jointly **AEMeasurable** sequence, weaker than the former separate
Measurable coordinates. The original specialized wrapper and reviewed-axiom entry are removed.
`IID/Law` remains the owner of its nontrivial finite convolution-power law, not an empty module.

## Declaration inventory and disposition

The file gives the namespace context. Names below are exact declaration suffixes under
`BranchProc.ProbabilityTheory`, except StrongLaw/TailGrowth under `.HasLaw`.
References count external Core/test files mentioning the name, including headers/audits;
they are migration evidence, not a claim that every textual mention is a proof call.
Examples show up to two actual reference paths. Internal proof helpers are not public API.

### `BranchProc/Probability/Sequence/IID/Basic.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `iidSequenceLaw` | Measure.infinitePi | notation-only existing definition; retained this checkpoint to avoid changing the many law signatures; not a new probability object | 386; `BranchProc/Probability/Process/Levy/MarginalLaws.lean`, `BranchProc/Probability/Process/Brownian/SmallDeviation/Corridor/Lemmas/LowerBound.lean` |
| `iidSequenceLaw.instIsProbabilityMeasure` | Measure.infinitePi probability instance | thin typeclass convenience; retained with current notation, not new mathematics | 0;  |
| `iidSequenceLaw_map_apply` | Measure.infinitePi_map_eval | thin specialization; migration candidate with the product notation, not a new law theorem | 22; `BranchProc/Probability/Process/RandomWalk/Fluctuation/Oscillation.lean`, `BranchProc/Probability/Process/RandomWalk/Kernel/Basic.lean` |
| `iidSequenceLaw_map_finPrefix` | Measure.map_infinitePi_infinitePi_of_inj; Measure.infinitePi_eq_pi | finite/infinite representation specialization; retain current finite-block clients, no separate construction | 6; `BranchProc/Probability/Process/RandomWalk/Fluctuation/SparreAndersen/Rotation/Probability.lean`, `BranchProc/Probability/Process/RandomWalk/Fluctuation/SparreAndersen/Survival/Lemmas/FiniteVarianceLower.lean` |
| `iidSequenceLaw_independent` | iIndepFun_infinitePi | thin specialization; migration candidate, not a second independence proof | 17; `BranchProc/Probability/Process/RandomWalk/Fluctuation/Oscillation.lean`, `BranchProc/Probability/Process/RandomWalk/Kernel/Basic.lean` |
| `iidSequenceLaw_measure_forall_lt` | Measure.infinitePi_pi / finite product cylinder probability | single-cylinder specialization; retained current clients; no new independence result | 4; `BranchProc/Probability/Process/RandomWalk/Kernel/Killed/Return/Entrance.lean`, `BranchProc/Probability/Process/RandomWalk/Rademacher/Terminal/Law.lean` |
| `iidSequenceLaw_map_coordinatewise` | Measure.infinitePi_map_pi | proof now calls the exact native map theorem; former independent-family reconstruction removed; retained notation specialization | 19; `BranchProc/Probability/Process/RandomWalk/Rademacher/Terminal/Law.lean`, `BranchProc/Probability/Process/RandomWalk/Fluctuation/Ladder/Descending/FiniteVariance.lean` |
| `iidSequenceLaw_map_natAdd` | Measure.map_infinitePi_infinitePi_of_inj | thin reindexing specialization; keep at current stop/shift boundary, candidate to inline with notation migration | 6; `BranchProc/Probability/Process/RandomWalk/Fluctuation/Oscillation.lean`, `BranchProc/Probability/Process/RandomWalk/Path/Block/Law/Basic.lean` |
| `iidSequenceLaw_map_blockCoordinates` | iidSequenceLaw_map_natAdd; Measure.map_map | finite block observation transport; retain shared use rather than duplicate client calculations | 7; `BranchProc/Probability/Process/RandomWalk/SmallDeviation/Drawdown/FiniteVarianceUpper/Lemmas/ConditionalBlocks.lean`, `BranchProc/Probability/Process/RandomWalk/SmallDeviation/DriftedTube/FiniteVarianceUpper/Lemmas/Blocks.lean` |
| `iidSequenceLaw_measure_blockCoordinates_preimage_eq_pi` | Measure.map_apply; finite/infinite product reindexing | finite observed block law; retain representation bridge | 5; `BranchProc/Probability/Process/RandomWalk/SmallDeviation/Entrance/NormalDomain.lean`, `BranchProc/Probability/Process/RandomWalk/SmallDeviation/Entrance/Lemmas/Rotation/PathBallLaw.lean` |
| `iidSequenceLaw_measure_exists_mem_le` | measure_iUnion_le; infinitePi_map_eval | finite candidate union bound; retained existing clients, no new measure construction | 3; `BranchProc/Probability/Process/RandomWalk/Path/Truncation/Concentration.lean`, `BranchProc/Probability/Process/RandomWalk/Path/Truncation/Maximal/SecondMoment.lean` |

### `BranchProc/Probability/Sequence/IID/Blocks/Consecutive.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `indepFun_blockCoordinates_natAdd` | iIndepFun.indepFun_set / finset; comp; existing finSucc | retain coordinate-block assembly; finite pair case derives from complete tail, not a parallel proof | 2; `BranchProc/Probability/Sequence/IID/StoppingTime.lean`, `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |
| `indepFun_blockCoordinates_blockCoordinates` | iIndepFun.indepFun_set / finset; comp; existing finSucc | retain coordinate-block assembly; finite pair case derives from complete tail, not a parallel proof | 9; `BranchProc/Probability/Process/RandomWalk/SmallDeviation/Drawdown/FiniteVarianceUpper/Lemmas/ConditionalBlocks.lean`, `BranchProc/Probability/Process/RandomWalk/SmallDeviation/DriftedTube/FiniteVarianceUpper/Lemmas/Blocks.lean` |
| `iIndepFun_variableConsecutiveBlockCoordinates` | iIndepFun.indepFun_set / finset; comp; existing finSucc | retain coordinate-block assembly; finite pair case derives from complete tail, not a parallel proof | 2; `BranchProc/Probability/Process/RandomWalk/Path/Block/Law/Basic.lean`, `BranchingProcessTest/RandomWalk/Blocks/FiniteDimensionalIndependentBlocks.lean` |
| `indepFun_variableConsecutiveBlockCoordinates_next` | iIndepFun.indepFun_set / finset; comp; existing finSucc | retain coordinate-block assembly; finite pair case derives from complete tail, not a parallel proof | 1; `BranchProc/Probability/Process/RandomWalk/Path/Block/Law/Basic.lean` |
| `indepFun_consecutiveBlockCoordinates_next` | iIndepFun.indepFun_set / finset; comp; existing finSucc | retain coordinate-block assembly; finite pair case derives from complete tail, not a parallel proof | 0;  |
| `iIndepFun_consecutiveBlockCoordinates` | iIndepFun.indepFun_set / finset; comp; existing finSucc | retain coordinate-block assembly; finite pair case derives from complete tail, not a parallel proof | 1; `BranchingProcessTest/RandomWalk/Blocks/FiniteDimensionalIndependentBlocks.lean` |
| `iidSequenceLaw_measure_forall_consecutiveBlockEvent` | iIndepFun.indepFun_set / finset; comp; existing finSucc | retain coordinate-block assembly; finite pair case derives from complete tail, not a parallel proof | 4; `BranchProc/Probability/Process/RandomWalk/SmallDeviation/HorizontalTube/Blocks/UpperBound.lean`, `BranchProc/Probability/Process/RandomWalk/FunctionalLimit/Conditioned/FirstWindow/Existence.lean` |
| `iidSequenceLaw_measure_forall_variableConsecutiveBlockEvent` | iIndepFun.indepFun_set / finset; comp; existing finSucc | retain coordinate-block assembly; finite pair case derives from complete tail, not a parallel proof | 5; `BranchProc/Probability/Process/RandomWalk/Fluctuation/SparreAndersen/Composition/Lemmas/BlockProbability/IIDFactorization.lean`, `BranchProc/Probability/Process/RandomWalk/Path/Block/Partition/Range.lean` |

### `BranchProc/Probability/Sequence/IID/Blocks/FiniteCover.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `iidSequenceLaw_measure_mul_le_card_mul_of_finite_block_cover` | outer-measure finite cover bound; shared prefix independence | retain quantitative finite-cover assembly, not a new probability model | 3; `BranchProc/Probability/Process/RandomWalk/SmallDeviation/Entrance/FiniteVariance/Lemmas/EndpointBridge.lean`, `BranchProc/Probability/Process/RandomWalk/Path/Block/Corridor/FiniteBridge.lean` |

### `BranchProc/Probability/Sequence/IID/Blocks/Prefix.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `iidSequenceLaw_measure_prefix_inter_block_eq_mul` | iIndepFun.indepFun_set via Consecutive; measurable comap | retain finite-prefix event API; proof is a consolidation candidate with complete-tail theorem; preserve cited source route before replacing | 4; `BranchProc/Probability/Process/RandomWalk/Rademacher/Terminal/Law.lean`, `BranchProc/Probability/Process/RandomWalk/SmallDeviation/Entrance/Robust/Lemmas/Edge/IndependentPrefixFactorization.lean` |

### `BranchProc/Probability/Sequence/IID/Blocks/SpeedComparison.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `expectedCycleMean_le_limit_of_cycleLowerBound` | strong_law_ae; Tendsto.comp; limit order comparison | retain random-cycle speed comparison; fixed-length cases derive from it, no second strong-law proof | 1; `BranchingProcessTest/Probability/Sequence/IID/CycleSpeed.lean` |
| `limit_le_expectedCycleMean_of_cycleUpperBound` | strong_law_ae; Tendsto.comp; limit order comparison | retain random-cycle speed comparison; fixed-length cases derive from it, no second strong-law proof | 1; `BranchingProcessTest/Probability/Sequence/IID/CycleSpeed.lean` |
| `expectedCycleReward_div_meanDuration_le_limit` | strong_law_ae; Tendsto.comp; limit order comparison | retain random-cycle speed comparison; fixed-length cases derive from it, no second strong-law proof | 1; `BranchingProcessTest/Probability/Sequence/IID/CycleSpeed.lean` |
| `limit_le_expectedCycleReward_div_meanDuration` | strong_law_ae; Tendsto.comp; limit order comparison | retain random-cycle speed comparison; fixed-length cases derive from it, no second strong-law proof | 1; `BranchingProcessTest/Probability/Sequence/IID/CycleSpeed.lean` |
| `limit_le_expectedBlockMean_of_blockUpperBound` | strong_law_ae; Tendsto.comp; limit order comparison | retain random-cycle speed comparison; fixed-length cases derive from it, no second strong-law proof | 1; `BranchingProcessTest/Probability/Sequence/IID/CycleSpeed.lean` |
| `expectedBlockMean_le_limit_of_blockLowerBound` | strong_law_ae; Tendsto.comp; limit order comparison | retain random-cycle speed comparison; fixed-length cases derive from it, no second strong-law proof | 1; `BranchingProcessTest/Probability/Sequence/IID/CycleSpeed.lean` |

### `BranchProc/Probability/Sequence/IID/Blocks/StoppingTime.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `iidBlockEventAfter` | complete-tail stopping result; native countable measure additivity | retain bounded/finite-block event specializations; old cell independence proof already replaced | 2; `BranchProc/Probability/Process/RandomWalk/Path/Block/Law/StoppingTime.lean`, `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |
| `iidSequenceLaw_measure_stoppingTimeCell_inter_blockEvent_eq_mul` | complete-tail stopping result; native countable measure additivity | retain bounded/finite-block event specializations; old cell independence proof already replaced | 3; `BranchProc/Probability/Process/RandomWalk/Path/Block/Law/StoppingTime.lean`, `BranchingProcessTest/RandomWalk/StoppingTime/BlockExcursion.lean` |
| `iidSequenceLaw_measure_boundedStoppingTime_iidBlockEventAfter_eq_mul` | complete-tail stopping result; native countable measure additivity | retain bounded/finite-block event specializations; old cell independence proof already replaced | 3; `BranchProc/Probability/Process/RandomWalk/Path/Block/Law/FirstCrossing.lean`, `BranchingProcessTest/RandomWalk/StoppingTime/BlockExcursion.lean` |
| `iidSequenceLaw_measure_iidBlockEventAfter_le` | complete-tail stopping result; native countable measure additivity | retain bounded/finite-block event specializations; old cell independence proof already replaced | 2; `BranchProc/Probability/Process/RandomWalk/Path/Block/Law/StoppingTime.lean`, `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |

### `BranchProc/Probability/Sequence/IID/CharacteristicFunction.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `iidSequenceLaw_charFun_sum` | iIndepFun.charFun_map_fun_finsetSum_eq_prod | characteristic-function specialization; retain shared finite-convolution/scalar-attraction clients; not a new CF theorem | 3; `BranchProc/Probability/Distributions/DomainOfAttraction/CharacteristicFunction.lean`, `BranchProc/Probability/Sequence/IID/Law.lean` |

### `BranchProc/Probability/Sequence/IID/GeometricReward/Definitions.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `geometricFailurePrefix` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 4; `BranchProc/Probability/Sequence/IID/GeometricReward/FirstMoment.lean`, `BranchProc/Probability/Sequence/IID/GeometricReward/Lemmas/FailurePrefix.lean` |
| `measurableSet_geometricFailurePrefix` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 2; `BranchProc/Probability/Sequence/IID/GeometricReward/FirstMoment.lean`, `BranchProc/Probability/Sequence/IID/GeometricReward/Lemmas/FailurePrefix.lean` |
| `geometricPrefixRewardTerm` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 6; `BranchProc/Probability/Sequence/IID/GeometricReward/FirstMoment.lean`, `BranchProc/Probability/Sequence/IID/GeometricReward/Lemmas/FailurePrefix.lean` |

### `BranchProc/Probability/Sequence/IID/GeometricReward/ExponentialTransform.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `geometricFailureExponentialTerm` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 1; `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/Completion/Lemmas/FailureDisplacement.lean` |
| `geometricFailureExponentialTerm_tsum_eq_of_first_success` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 2; `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/Completion/Lemmas/WaitingTime.lean`, `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/Completion/Lemmas/FailureDisplacement.lean` |
| `iidGeometricFailureExponentialTransform` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 3; `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/Completion/Lemmas/WaitingTime.lean`, `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/Completion/Lemmas/FailureDisplacement.lean` |

### `BranchProc/Probability/Sequence/IID/GeometricReward/FirstMoment.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `iidGeometricReward_integrable` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 2; `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/Completion/Lemmas/TrialIndependence.lean`, `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/Completion/Lemmas/FailureDisplacement.lean` |
| `iidGeometricReward_integral` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 2; `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/Completion/Lemmas/TrialIndependence.lean`, `BranchProc/Probability/BranchingRandomWalk/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/Completion/Lemmas/FailureDisplacement.lean` |
| `iidGeometricFailurePositiveReward_integral` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 2; `BranchingProcessTest/Branching/Selection/NSelection/Frontier/AsymptoticSpeed/SelectedPath/GeometricFirstMoment.lean`, `BranchingProcessTest/Probability/BranchingRandomWalk/GeometricTrialFirstMomentAxioms.lean` |
| `iidGeometricSplitCycle_integral` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 0;  |
| `iidGeometricSplitCycle_positiveReward_le` | native independent-vector integration; lintegral_tsum / integral_tsum; geometric series | retain pathwise trial/reward calculation: current reward may depend on current success, unlike a scalar geometricMeasure | 1; `BranchingProcessTest/Probability/BranchingRandomWalk/GeometricTrialFirstMomentAxioms.lean` |

### `BranchProc/Probability/Sequence/IID/GeometricReward/Lemmas/FailurePrefix.lean` — internal support

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `indep_geometricFailurePrefix_current` | native IndepFun finite vectors; integral factorization | keep internal: exact failed-prefix reward support, not a public general theorem | 1; `BranchProc/Probability/Sequence/IID/GeometricReward/FirstMoment.lean` |
| `integral_geometricPrefixRewardTerm` | native IndepFun finite vectors; integral factorization | keep internal: exact failed-prefix reward support, not a public general theorem | 1; `BranchProc/Probability/Sequence/IID/GeometricReward/FirstMoment.lean` |

### `BranchProc/Probability/Sequence/IID/Law.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `iidSequenceLaw_map_sum_range_eq_convPower` | Measure.ext_of_charFun; charFun convolution product | finite-sum/convolution law bridge; retained, avoids separate client uniqueness proofs | 2; `BranchProc/Probability/Process/Levy/MarginalLaws.lean`, `BranchProc/Probability/Distributions/Stable/Gaussian/Basic.lean` |

### `BranchProc/Probability/Sequence/IID/StoppingTime.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `measurable_natStoppingTime` | native stopped sigma-algebra; independent coordinate sets; disjoint cells; Iterate | retain genuine complete-tail/stopped-mark result; no topology, moments or deterministic bound for finite natural times | 1; `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |
| `measurable_stoppedShift` | native stopped sigma-algebra; independent coordinate sets; disjoint cells; Iterate | retain genuine complete-tail/stopped-mark result; no topology, moments or deterministic bound for finite natural times | 1; `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |
| `iidSequenceLaw_measure_stoppedShift_inter` | native stopped sigma-algebra; independent coordinate sets; disjoint cells; Iterate | retain genuine complete-tail/stopped-mark result; no topology, moments or deterministic bound for finite natural times | 2; `BranchProc/Probability/Sequence/IID/Blocks/StoppingTime.lean`, `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |
| `iidSequenceLaw_map_stoppedShift` | native stopped sigma-algebra; independent coordinate sets; disjoint cells; Iterate | retain genuine complete-tail/stopped-mark result; no topology, moments or deterministic bound for finite natural times | 1; `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |
| `indepFun_stoppedMark_stoppedShift` | native stopped sigma-algebra; independent coordinate sets; disjoint cells; Iterate | retain genuine complete-tail/stopped-mark result; no topology, moments or deterministic bound for finite natural times | 1; `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |
| `iIndepFun_stoppedCycleMarks` | native stopped sigma-algebra; independent coordinate sets; disjoint cells; Iterate | retain genuine complete-tail/stopped-mark result; no topology, moments or deterministic bound for finite natural times | 1; `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |
| `identDistrib_stoppedCycleMark` | native stopped sigma-algebra; independent coordinate sets; disjoint cells; Iterate | retain genuine complete-tail/stopped-mark result; no topology, moments or deterministic bound for finite natural times | 1; `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |

### `BranchProc/Probability/Sequence/IID/StrongLaw.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `ae_tendsto_average` | strong_law_ae; HasLaw.integral_comp; ae_of_ae_map | whole-law transport deriving independence/integral identification; retain, explicitly not a new SLLN proof | 2; `BranchProc/Probability/BranchingProcess/Spine/LocalBias/Homogeneous/Convergence/LogSlope.lean`, `BranchingProcessTest/Branching/HomogeneousSpine.lean` |
| `ae_eventually_sum_ge_mul_nat_of_integrable_negativePart` | strong_law_ae after min(x,0); HasLaw transport | one-sided first-moment consequence allowing infinite positive moment; retain | 2; `BranchProc/Probability/BranchingProcess/Spine/LocalBias/Homogeneous/Convergence/Degeneracy.lean`, `BranchingProcessTest/Branching/HomogeneousSpine.lean` |

### `BranchProc/Probability/Sequence/IID/TailGrowth.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `ae_frequently_mul_nat_lt_of_infinite_positiveMoment` | measure_limsup_eq_one; integral tail-sum; HasLaw transport | infinite-moment tail consequence; retain | 2; `BranchProc/Probability/BranchingProcess/Spine/LocalBias/Homogeneous/Convergence/Degeneracy.lean`, `BranchingProcessTest/Branching/HomogeneousSpine.lean` |

### `BranchProc/Probability/Independence/Iterate.lean`

| Declaration | Native basis / content | Disposition | External files / examples |
|---|---|---|---|
| `iIndepFun_iterate_of_indepFun` | MeasurePreserving.iterate; native finite product-law criterion; existing finSucc | retain generic extraction theorem; no independent shifted-state assumption or parallel law | 2; `BranchProc/Probability/Sequence/IID/StoppingTime.lean`, `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |
| `identDistrib_iterate` | MeasurePreserving.iterate; native finite product-law criterion; existing finSucc | retain generic extraction theorem; no independent shifted-state assumption or parallel law | 2; `BranchProc/Probability/Sequence/IID/StoppingTime.lean`, `BranchingProcessTest/Probability/Sequence/IID/StoppingTime.lean` |

## Ownership and remaining simplification

* `iidSequenceLaw` is definitionally the same `Measure.infinitePi`; its name and basic
  marginal/independence wrappers are convenience debt, not independent foundational results.
  Removing that notation across law signatures is a separate coherent migration. This audit
  does **not** assert that all thin wrappers have been removed. Do not add more such wrappers.
* `Blocks/` owns finite observations and comparison estimates; complete stopped tails remain
  at `IID/StoppingTime`; the generic measure-preserving extraction is `Independence/Iterate`.
  Neither depends on BRW. Actual N-selected reset observations stay in Research.
* `GeometricReward/Lemmas/FailurePrefix` is internal one-proof support. The public geometric
  reward statements are retained; native `geometricMeasure` and its integral are a scalar
  counting distribution, not the joint stopped reward formula used here. No competing
  geometric distribution is defined.
* No global folder rewrite or dependency upgrade is justified by deleting an interface name.
  This checkpoint removes the exact native HasLaw duplicate and preserves real stop/restart
  results while the Mallein square-moment proof continues.
* Performance is measured by the full checkpoint report (wall times, compiler/toolchain,
  regression/axiom output). No claim that a folder name or fewer lines improves runtime;
  the already-isolated 4.36.0 performance candidate is unchanged.

## Checkpoint validation

`python3 scripts/check.py --scope full --output-dir
.lake/mallein-cycle-moment-core-resumed` exited zero. Its report records
445.70 s total wall time: tooling 25.62 s, full build 103.11 s,
205 fresh registered Lean regressions and reviewed-axiom checks 306.61 s,
import boundaries 5.40 s and Mathlib style 4.75 s, all exiting zero.
The desktop update interrupted the earlier `core-final` run during build;
that run is retained as interrupted evidence, not a passing verification.
This completed run uses the unchanged rc2 dependency pin. No Lean source
changed after it. The independent 4.36.0 upgrade candidate is not merged.
