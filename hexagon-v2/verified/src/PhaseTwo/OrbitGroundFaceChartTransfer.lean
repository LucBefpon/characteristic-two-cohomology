import PhaseTwo.OrbitGroundFacePresentation
import PhaseTwo.OrbitGroundFaceTransfer

/-! # Transporting the split algebra presentation to an isomorphic form -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 190000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
open WeightBlock GroundSection
variable [CharP K 2] {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data} {P : Finset F.P}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.frobeniusTwist.AlgebraAction R} {Y : G.frobeniusTwist.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
    {D : ℕ → Submodule K R} {Q : ℕ → Submodule K S} {f : R →ₐ[K] S}



namespace SectionChart

def carry {e : R ≃ₐ[K] S} (v : SectionChart d P X U D) (h : Bigraded X Y U V D Q e) :
    SectionChart d P Y V Q where
  equiv := e.symm.trans v.equiv
  translate i := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro w z
    have he : X.rep.action w (e.symm z) = e.symm (Y.rep.action w z) :=
      Equivariant.on_rep h.rational.backward w z
    change G.frobeniusTwist.leftRegular.rep.action w
      ((coefficient d P i).comp v.equiv.toLinearMap (e.symm z)) =
      (coefficient d P i).comp v.equiv.toLinearMap (e.symm (Y.rep.action w z))
    rw [← he]
    exact (Bar.FiniteGroup.intertwines_all _ _ _).mp (v.translate i) w (e.symm z)
  row m x := (v.row m _).trans (h.symm.grade m x)
  degree q x := (v.degree q _).trans (h.symm.degree q x)

theorem carry_apply {e : R ≃ₐ[K] S} (v : SectionChart d P X U D) (h : Bigraded X Y U V D Q e)
    (x : R) : (v.carry h).equiv (e x) = v.equiv x :=
  congrArg v.equiv (e.symm_apply_apply x)

end SectionChart

end
end PhaseTwo.OrbitGroundFace
