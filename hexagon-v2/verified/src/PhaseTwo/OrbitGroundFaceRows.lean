import PhaseTwo.CartanProjectScalar
import PhaseTwo.HeightCartan

/-! # Support is independent of the chosen split Cartan presentation -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
variable [CharP K 2] [Algebra.FiniteType K A]
open GroundSection WeightBlock
variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {X : G.frobeniusTwist.AlgebraAction B}
    {U : ℤ → Submodule K B} {D : ℕ → Submodule K B}
    (red : G.Reductive) (hs : UpperField.Matches F σ)
    (p q : GroundSection.Isomorphism d X U D)


omit [Algebra.FiniteType K A] in
theorem project_zero (i : d.Λ) (z : B) :
    project p i z = 0 ↔ read d i (p.equiv z) = 0 := by
  constructor
  · intro h
    rw [← at_index p i z,h,map_zero,map_zero]
  intro h
  apply p.equiv.injective
  rw [equiv_project,show (family d).component i (p.equiv z) = 0 from Subtype.ext h,
    map_zero,map_zero]

include red hs in
theorem support_le (i : d.Λ) (z : B) (hz : read d i (p.equiv z) = 0) :
    read d i (q.equiv z) = 0 := by
  have hr : RationalIso X p.action q.equiv := by
    rw [GroundSection.translates_unique p.translation q.translation]
    exact q.rational
  let T := q.equiv.trans p.equiv.symm
  have rat : RationalIso X X T := CohomologyHeight.trans hr
    (show RationalIso p.action X p.equiv.symm from ⟨p.rational.backward,p.rational.forward⟩)
  have eq (a : B) : p.equiv (T a) = q.equiv a := p.equiv.apply_symm_apply _
  have he : X.rep.Intertwines X.rep T.toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (fun u x => Equivariant.on_rep rat.forward u x)
  have hm (m : ℤ) (a : B) (ha : a ∈ U m) : T a ∈ U m := by
    rw [← p.row,eq,q.row]
    exact ha
  obtain ⟨c,hc⟩ := HeightCommutant.ground red hs p T.toLinearMap he hm
  rw [← eq,show read d i (p.equiv (T z)) = _ from hc i z,hz,smul_zero]

include red hs in
theorem same_support (i : d.Λ) (z : B) :
    project p i z = 0 ↔ project q i z = 0 := by
  rw [project_zero,project_zero]
  exact ⟨support_le red hs p q i z,support_le red hs q p i z⟩

end
end PhaseTwo.OrbitGroundFace
