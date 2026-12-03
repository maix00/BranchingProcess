/-
Copyright (c) 2026 WANG Yiyang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WANG Yiyang
-/

module

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.OrderDual
public import BranchProc.Combinatorics.BranchingWalk.Basic.Position.Basic
public import BranchProc.Combinatorics.BranchingWalk.Basic.Survival.SurviveAlong
public import BranchProc.Combinatorics.BranchingWalk.Basic.Survival.Basic

namespace BranchProc

/-!
# Time-indexed particle clouds

## Public declarations

A `Cloud Time Root α X` is an indexed particle cloud: at every time it holds a
set of particles, each one an initial root together with the address it sits at,
and `position` reads the position of a particle. Its `support` is the geometric
image `CloudSet Time X`. The branching-step data and the initial positions
generate the indexed cloud in `Cloud.ofBranchingWalk` (at a time map) and
`Cloud.discreteTimeCloud_ofBranchingWalk` (at the generations); the geometric
image is its `support`.
`Time` is only an indexing type here.  No temporal order or claim that it
contains the natural-number generations is built into `Cloud`.
The multi-root construction is primitive: each root supplies its own step
field and initial position, and the cloud is their union.  The single-root
construction is the special case with the singleton root type `Unit`.

The public API is:

- `CloudSet Time X` is a time-indexed family of point sets. `Cloud Time Root
  α X` records a time-indexed set of labelled particles and a position map on
  root-address pairs, retaining particle identity when positions coincide.
- `Cloud.support C` maps each particle slice through its position map to a
  geometric point set. `Cloud.mapPosition` changes the observation of
  positions and `Cloud.mapOrderDual` reverses their order.
- `Cloud.ofFinset s position` constructs a cloud directly from finite
  time-indexed slices `s : Time → Finset (RootIndexed.TreeNode Root α)` and a
  position map, with particles `↑(s t)` at time `t`.
- `Cloud.ofBranchingWalk d β time` has particles
  `{p | time p.2 = t ∧ surviveAlong (β.step p.1) [] p.2}` at time `t`, with
  position `β.initial p.1 + displaceWith d (β.step p.1) [] p.2`.
  `Cloud.discreteTimeCloud_ofBranchingWalk` uses address generation as time;
  its slices are exactly `survivingParticlesAt`.
- `Cloud.withFinsetParticles` replaces the labelled slices by finite
  populations while preserving positions. `CloudSet.map` pushes geometric
  point sets through a map, and `CloudSet.vertexSet` collects the space-time
  point set.
- `Cloud.ofBranchingWalk_mem_particles_child` characterizes a realized
  one-step child by survival of its slot; `Cloud.mem_ofBranchingWalk_particles_iff`
  gives the full time-slice characterization.

The public equations are
`(Cloud.ofFinset s position).particles t = ↑(s t)` and
`(Cloud.ofFinset s position).position r u = position r u`, stated by
`Cloud.ofFinset_particles` and `Cloud.ofFinset_position`;
`Cloud.withFinsetParticles_particles` and
`Cloud.withFinsetParticles_position` identify replacement slices and preserve
an existing position map; `Cloud.mapPosition_particles` and
`Cloud.mapPosition_position`, which preserve labels and apply the observation;
and `Cloud.ofBranchingWalk_position` and
`Cloud.discreteTimeCloud_ofBranchingWalk_position`, which give the accumulated
position `β.initial r + displaceWith d (β.step r) [] u`. The generation-indexed
identity is `Cloud.discreteTimeCloud_particles_eq_survivingParticlesAt`:
`(Cloud.discreteTimeCloud_ofBranchingWalk d β).particles k =
survivingParticlesAt β k`.

For geometric clouds, `CloudSet.mem_vertexSet` identifies membership in the
space-time vertex set, `CloudSet.ext` gives extensionality by time slices,
`CloudSet.support_mapPosition` states
`(C.mapPosition φ).support = C.support.map φ`, and
`CloudSet.mem_mapOrderDual_points` preserves membership under order reversal.

The indexed cloud retains particle identity, while its support takes the
geometric image at each time. For a branching walk, the time slice and
position are:

\[
\operatorname{particles}_t
=\{(r,u):\operatorname{time}(u)=t\text{ and }
\operatorname{surviveAlong}(\beta.\operatorname{step}(r),[],u)\},
\]
\[
\operatorname{support}(C).\operatorname{points}(t)
=\{\operatorname{position}(r,u):(r,u)\in\operatorname{particles}_t\},
\qquad
\operatorname{position}(r,u)
=\beta.\operatorname{initial}(r)+\operatorname{displaceWith}(d,\beta.\operatorname{step}(r),[],u).
\]
-/

@[expose] public section

namespace Combinatorics

namespace Branching

open _root_.BranchProc.Combinatorics.UlamHarris

/-- An indexed cloud of points in `X`. -/
structure CloudSet (Time X : Type*) where
  points : Time → Set X

/-- An indexed particle cloud of a branching walk: a particle is an initial root
together with the address it sits at, so the index of a cloud is the walk's own
data and not a free parameter. The index retains root and node identity even
when two particles have the same spatial position, unlike the geometric
`CloudSet` it maps to. -/
structure Cloud (Time Root α X : Type*) where
  particles : Time → Set (RootIndexed.TreeNode Root α)
  position : Root → TreeNode α → X

/-- Replace the particle slices of a cloud by finite labelled populations,
while retaining its position map. Particle identity, and hence multiplicity at
equal positions, is preserved. -/
def Cloud.withFinsetParticles {Time Root α X : Type*}
    (C : Cloud Time Root α X)
    (s : Time → Finset (RootIndexed.TreeNode Root α)) : Cloud Time Root α X where
  particles t := ↑(s t)
  position := C.position

@[simp] theorem Cloud.withFinsetParticles_particles {Time Root α X : Type*}
    (C : Cloud Time Root α X)
    (s : Time → Finset (RootIndexed.TreeNode Root α)) (t : Time) :
    (C.withFinsetParticles s).particles t = ↑(s t) :=
  rfl

@[simp] theorem Cloud.withFinsetParticles_position {Time Root α X : Type*}
    (C : Cloud Time Root α X)
    (s : Time → Finset (RootIndexed.TreeNode Root α)) (r : Root)
    (u : TreeNode α) :
    (C.withFinsetParticles s).position r u = C.position r u :=
  rfl

/-- Construct a particle cloud directly from finite labelled slices and a
position map. -/
def Cloud.ofFinset {Time Root α X : Type*}
    (s : Time → Finset (RootIndexed.TreeNode Root α))
    (position : Root → TreeNode α → X) : Cloud Time Root α X where
  particles t := ↑(s t)
  position := position

@[simp] theorem Cloud.ofFinset_particles {Time Root α X : Type*}
    (s : Time → Finset (RootIndexed.TreeNode Root α))
    (position : Root → TreeNode α → X) (t : Time) :
    (Cloud.ofFinset s position).particles t = ↑(s t) :=
  rfl

@[simp] theorem Cloud.ofFinset_position {Time Root α X : Type*}
    (s : Time → Finset (RootIndexed.TreeNode Root α))
    (position : Root → TreeNode α → X) (r : Root) (u : TreeNode α) :
    (Cloud.ofFinset s position).position r u = position r u :=
  rfl

def Cloud.support {Time Root α X : Type*} (C : Cloud Time Root α X) :
    CloudSet Time X where
  points t := (fun p : RootIndexed.TreeNode Root α => C.position p.1 p.2) '' C.particles t

/-- Apply an observation to every particle position while preserving particle
identity and time slices. -/
def Cloud.mapPosition {Time Root α X Y : Type*} (φ : X → Y)
    (C : Cloud Time Root α X) : Cloud Time Root α Y where
  particles := C.particles
  position r u := φ (C.position r u)

@[simp] theorem Cloud.mapPosition_particles {Time Root α X Y : Type*}
    (φ : X → Y) (C : Cloud Time Root α X) (t : Time) :
    (C.mapPosition φ).particles t = C.particles t :=
  rfl

@[simp] theorem Cloud.mapPosition_position {Time Root α X Y : Type*}
    (φ : X → Y) (C : Cloud Time Root α X) (r : Root) (u : TreeNode α) :
    (C.mapPosition φ).position r u = φ (C.position r u) :=
  rfl

/-- The cloud of a walk read at a time map: the particles alive at `t` are the
realized addresses read at `t`. A walk's selection compares positions, so the time
a cloud is read at is extra structure and not part of the walk. -/
def Cloud.ofBranchingWalk {Time Root α Mark Position : Type*}
    [AddCommMonoid Position] (d : Mark → Position)
    (β : RootIndexed.BranchingWalk Root α Mark Position)
    (time : TreeNode α → Time) : Cloud Time Root α Position where
  particles t := {p | time p.2 = t ∧ surviveAlong (β.step p.1) [] p.2}
  position := β.position d

/-- The cloud of a walk read at the generations: the particles alive at
generation `n` are the realized addresses of depth `n`. The generation is the
length of the address, so this is `Cloud.ofBranchingWalk` at `fun u => u.length`. -/
def Cloud.discreteTimeCloud_ofBranchingWalk {Root α Mark Position : Type*}
    [AddCommMonoid Position] (d : Mark → Position)
    (β : RootIndexed.BranchingWalk Root α Mark Position) :
    Cloud ℕ Root α Position :=
  Cloud.ofBranchingWalk d β generation

@[simp] theorem Cloud.ofBranchingWalk_position
    {Time Root α Mark Position : Type*} [AddCommMonoid Position]
    (d : Mark → Position)
    (β : RootIndexed.BranchingWalk Root α Mark Position)
    (time : TreeNode α → Time) (r : Root) (u : TreeNode α) :
    (Cloud.ofBranchingWalk d β time).position r u =
      β.initial r + displaceWith d (β.step r) [] u :=
  rfl

@[simp] theorem Cloud.discreteTimeCloud_ofBranchingWalk_position
    {Root α Mark Position : Type*} [AddCommMonoid Position]
    (d : Mark → Position)
    (β : RootIndexed.BranchingWalk Root α Mark Position)
    (r : Root) (u : TreeNode α) :
    (Cloud.discreteTimeCloud_ofBranchingWalk d β).position r u =
      β.initial r + displaceWith d (β.step r) [] u :=
  rfl

/-- A child `u ++ [j]` of a realized node `u` of the root `r` is a particle of
the walk's cloud at its own time exactly when the slot `j` survives in the step
at `u`. The cloud is indexed by `RootIndexed.TreeNode Root α` and the slots of one step by
`α`, so this is the correspondence between the two indexings: a rank in the cloud
and a rank in the step can only be compared through it. -/
theorem Cloud.ofBranchingWalk_mem_particles_child
    {Root α Mark Position Time : Type*} [AddCommMonoid Position]
    (d : Mark → Position) (β : RootIndexed.BranchingWalk Root α Mark Position)
    (time : TreeNode α → Time)
    {r : Root} {u : TreeNode α}
    (hu : surviveAlong (β.step r) [] u) (j : α) :
    ((r, u ++ [j]) : RootIndexed.TreeNode Root α) ∈
        (Cloud.ofBranchingWalk d β time).particles (time (u ++ [j])) ↔
      survive (β.step r u) j := by
  have hmem : ((r, u ++ [j]) : RootIndexed.TreeNode Root α) ∈
      (Cloud.ofBranchingWalk d β time).particles (time (u ++ [j])) ↔
      surviveAlong (β.step r) [] (u ++ [j]) := by
    simp [Cloud.ofBranchingWalk]
  rw [hmem, surviveAlong_root_append_singleton_iff]
  exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩

/-- Transport an indexed cloud to the order-dual value type. The particles are the
same; only the positions are read in the reversed order. -/
def Cloud.mapOrderDual (C : Cloud Time Root α X) :
    Cloud Time Root α (OrderDual X) where
  particles := C.particles
  position r u := OrderDual.toDual (C.position r u)

namespace CloudSet

variable {Time X : Type*}

instance : Membership (Time × X) (CloudSet Time X) where
  mem C p := p.2 ∈ C.points p.1

/-- Push a geometric cloud through an arbitrary observation of its points. -/
def map {Y : Type*} (φ : X → Y) (C : CloudSet Time X) : CloudSet Time Y where
  points t := φ '' C.points t

/-- The space-time set of all points of a cloud. -/
def vertexSet (C : CloudSet Time X) : Set (Time × X) :=
  {p | p ∈ C}

@[simp] theorem mem_vertexSet (C : CloudSet Time X) (p : Time × X) :
    p ∈ C.vertexSet ↔ p ∈ C :=
  Iff.rfl

@[ext] theorem ext {C D : CloudSet Time X}
    (h : ∀ t x, x ∈ C.points t ↔ x ∈ D.points t) : C = D := by
  cases C with
  | mk Cpoints =>
    cases D with
    | mk Dpoints =>
      congr
      funext t
      ext x
      exact h t x

@[simp] theorem support_mapPosition {Root α Y : Type*} (φ : X → Y)
    (C : Cloud Time Root α X) :
    (C.mapPosition φ).support = C.support.map φ := by
  apply CloudSet.ext
  intro t y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨C.position p.1 p.2, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨p, hp, hpx⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    change φ (C.position p.1 p.2) = φ x
    exact congrArg φ hpx

/-- Transport a cloud to the order-dual value type. Reversing the order on
positions reverses the order on every time slice. -/
def mapOrderDual (C : CloudSet Time X) : CloudSet Time (OrderDual X) where
  points t := OrderDual.toDual '' C.points t

@[simp] theorem mem_mapOrderDual_points (C : CloudSet Time X) (t : Time)
    (x : X) :
    OrderDual.toDual x ∈ (C.mapOrderDual).points t ↔ x ∈ C.points t := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyx' : y = x := OrderDual.toDual_inj.mp hyx
    simpa [hyx'] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end CloudSet

/-- The particles of a walk's cloud at a time are exactly the surviving particles whose time is that
time: the cloud's slices are the time slices of the walk's realized particles, so the value of
`Cloud.particles` over all times is the set of descendants of the root particles. -/
theorem Cloud.mem_ofBranchingWalk_particles_iff {Time Root α Mark Position : Type*} [AddCommMonoid Position]
    (d : Mark → Position) (β : RootIndexed.BranchingWalk Root α Mark Position)
    (time : TreeNode α → Time) (t : Time)
    (p : RootIndexed.TreeNode Root α) :
    p ∈ (Cloud.ofBranchingWalk d β time).particles t ↔
      time p.2 = t ∧ p ∈ survivingParticles β := by
  unfold Cloud.ofBranchingWalk
  change time p.2 = t ∧ surviveAlong (β.step p.1) [] p.2 ↔
    time p.2 = t ∧ p ∈ survivingParticles β
  rw [← mem_survivingParticles_iff_surviveAlong]

/-- Reading a walk's cloud at the generations cuts the surviving particles by generation: the slice
at `k` is exactly the surviving particles of generation `k`. -/
theorem Cloud.discreteTimeCloud_particles_eq_survivingParticlesAt {Root α Mark Position : Type*}
    [AddCommMonoid Position] (d : Mark → Position)
    (β : RootIndexed.BranchingWalk Root α Mark Position) (k : ℕ) :
    (Cloud.discreteTimeCloud_ofBranchingWalk d β).particles k = survivingParticlesAt β k := by
  ext p
  simp only [Cloud.discreteTimeCloud_ofBranchingWalk]
  rw [Cloud.mem_ofBranchingWalk_particles_iff, mem_survivingParticlesAt_iff, generation_def,
    and_comm]

end Branching

end Combinatorics

end
