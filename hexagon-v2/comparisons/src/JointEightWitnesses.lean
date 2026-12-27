import JointEightTheorem
import FrobBridgeMain

/-! Typecheck the theorem on the projections of one simultaneous choice.
The probes below do not manufacture a second family of witnesses. -/
noncomputable section
namespace JointEight
open Char2Atlas QuotAtlas FrobBridge TargetBridge CharTwo CharTwo.AffineGroup
open CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Trace
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 165000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data) (x : Null G) (p : d.RootGroups)

-- Both applications use the two branches of the same RealizedPair.
#check
  let a := (simultaneous_sheaves red d).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let b := a.2.2.2.2.2.2.2.2.2.2
  let marks := b.choose_spec.choose_spec.choose_spec
  let pair := (marks.2 x).choose_spec.choose_spec.choose_spec
  let s := pair.2.2.2.2.2.2.2.2.2.2.2.choose_spec
  let operators := s.choose_spec.choose_spec
  orbit_embedding s.choose operators.choose

#check
  let a := (simultaneous_sheaves red d).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let b := a.2.2.2.2.2.2.2.2.2.2
  let marks := b.choose_spec.choose_spec.choose_spec
  let pair := (marks.2 x).choose_spec.choose_spec.choose_spec
  let s := pair.2.2.2.2.2.2.2.2.2.2.2.choose_spec
  let operators := s.choose_spec.choose_spec
  orbit_embedding s.choose_spec.choose operators.choose_spec.choose

-- The dense family has splittingOnly, so only the common extension applies.
#check
  let a := (simultaneous_sheaves red d).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let b := a.2.2.2.2.2.2.2.2.2.2
  let marks := b.choose_spec.choose_spec.choose_spec
  let row := marks.1 p
  let m := row.choose_spec.2.choose
  let O := openSpec K (zariski (charts (tateRoot red row.choose)))
  fun (Y D : Type) [TopologicalSpace Y] [TopologicalSpace D] (P : LRS K Y) (M : LRS K D)
      [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]
      (prod : Binary P (Spec K A) M) (act : LRS.Hom M P) (i : LRS.Hom O P)
      (aff : AffineOpens P) (sep : Separated P) (hi : i.IsOpenImmersion)
      (he : Equivariant (G.tateUntwist red.smooth) prod act i) =>
    at_embedding b.choose m aff sep hi he

-- Unspecialized types, so the hypotheses of the comparisons are visible.
#check JointEight.marked_canonical
#check JointEight.at_embedding
#check JointEight.same_target
#check JointEight.action_square
#check JointEight.closed_kernel
#check JointEight.closed_stalk
#check JointEight.global_of_model
#check JointEight.orbit_embedding

-- Complete the per-file axiom reports for the public helper declarations.
#print axioms JointEight.absoluteSpace
#print axioms JointEight.arrow
#print axioms JointEight.compare_coord
#print axioms JointEight.fieldChange
#print axioms JointEight.change_coord
#print axioms JointEight.localOperator
#print axioms JointEight.local_along
#print axioms JointEight.target_along
#print axioms JointEight.target_lifts
#print axioms JointEight.translatedOpen
#print axioms JointEight.closedArrow
#print axioms JointEight.translationOn
#print axioms JointEight.model_germ
#print axioms JointEight.underlying
#print axioms JointEight.readField
#print axioms JointEight.read_map
#print axioms JointEight.read_onto
#print axioms JointEight.pulled
#print axioms JointEight.inhabited
#print axioms JointEight.algebra
#print axioms JointEight.newChart
#print axioms JointEight.value
#print axioms JointEight.ratio
#print axioms JointEight.point

#print axioms TargetBridge.AffineOpens.inputs
#print axioms FrobBridge.onSource_spec
#print axioms FrobBridge.AtTarget.uniform
#print axioms ProjBridge.Coordinates.global
#print axioms FrobBridge.simultaneous_sheaves
#print axioms JointEight.at_embedding
#print axioms JointEight.orbit_embedding
end JointEight
end
