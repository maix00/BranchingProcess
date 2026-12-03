/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import BranchProc.Probability.Process.Path.Skorokhod.Corridor.RationalCoordinate

namespace BranchProc

/-!
# Endpoint windows for a seven-window corridor cover

## Public declarations

- `ProbabilityTheory.Corridor.EndpointBlocks.shift i = 3−i`, for `i : Fin 7`,
  lists the seven window centres.
- `ProbabilityTheory.Corridor.EndpointBlocks.rationalEvent a ε i` is the
  corridor `(-a,a)` with terminal interval `((shift i−1)εa,(shift i+1)εa]`.

These deterministic path events are used in A. A. Mogul'skii (1974),
“Small deviations in the sample function space”, Lemma 3 (33),
pp. 761--762; *Teoriya Veroyatnostei i ee Primeneniya* 19(4), 755--765;
English translation, *Theory of Probability and Its Applications* 19(4)
(1975), 726--736, DOI:10.1137/1119081. Probability bounds have the separate
owner `Probability.Process.IndepIncrements.Corridor.EndpointBlocks`.
-/

@[expose] public section

namespace ProbabilityTheory

/-- The integer shift represented by one of seven endpoint windows. -/
def Corridor.EndpointBlocks.shift (i : Fin 7) : ℝ := 3 - (i.val : ℝ)

/-- A full rational block path confined to `(-a,a)` and ending in
`Set.Ioc ((Corridor.EndpointBlocks.shift i - 1) * ε * a)
((Corridor.EndpointBlocks.shift i + 1) * ε * a)`. -/
def Corridor.EndpointBlocks.rationalEvent (a ε : ℝ) (i : Fin 7) :
    Set (↑RationalCoordinate.UnitInterval → ℝ) :=
  Skorokhod.rationalCoordinateCorridorIocReturnWithMargin
    (-a) a ((Corridor.EndpointBlocks.shift i - 1) * ε * a)
      ((Corridor.EndpointBlocks.shift i + 1) * ε * a)


end ProbabilityTheory

end
