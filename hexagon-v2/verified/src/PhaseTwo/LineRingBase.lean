import PhaseTwo.LineRingCover
import PhaseTwo.LineRingAction

/-! # Polynomial integration commutes with scalar extension of the group -/
namespace PhaseTwo.LineRing
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] polynomial_reduced
variable (red : G.Reductive)
variable {L : Type} [Field L] [Algebra K L] [CharP L 2]
variable [Algebra L R] [IsScalarTower K L R] [IsReduced (L ⊗[K] G.Cone)]
    [IsReduced (L ⊗[K] G.Involutions)] [IsReduced R]
    (y : (G.extendField L).Cone →ₐ[L] R)

omit [IsReduced (L ⊗[K] G.Involutions)] in
theorem ray_base :
    ray ((G.scalarCone_extends L red.smooth).point y) =
      (G.scalarCone_extends L red.smooth).point (ray y) := by
  have he : CAlgHom.comp ((G.scalarCone_extends L red.smooth).point y) =
      (G.scalarCone_extends L red.smooth).point (CAlgHom.comp y) := AlgHom.ext fun _ => rfl
  rw [ray_reduced,ray_reduced,he,LineField.scale_base red L]

theorem pair_base (q : (G.extendField L).Involutions →ₐ[L] R[X]) :
    Paired red (ray ((G.scalarCone_extends L red.smooth).point y))
      ((G.scalarI_extends L).point q) ↔ Paired (red.extendField L) (ray y) q := by
  rw [ray_base red,paired_base]

theorem exists_base :
    (∃! q, Paired red (ray ((G.scalarCone_extends L red.smooth).point y)) q) ↔
      ∃! q, Paired (red.extendField L) (ray y) q := by
  constructor
  · rintro ⟨q,h,_⟩
    obtain ⟨w,hw⟩ := (FieldTest.points (G.scalarI_extends L) (R := R[X])).symm.surjective q
    change (G.scalarI_extends L).point w = q at hw
    have h' := (pair_base red y w).mp (by rw [hw]; exact h)
    exact ⟨w,h',fun _ hz => hz.right h'⟩
  rintro ⟨w,h,_⟩
  have h' := (pair_base red y w).mpr h
  exact ⟨_,h',fun _ hz => hz.right h'⟩

theorem integration_base :
    (∃! q, Integrates red ((G.scalarCone_extends L red.smooth).point y) q) ↔
      ∃! q, Integrates (red.extendField L) y q := by
  rw [unique_iff,unique_iff,exists_base]

end
end PhaseTwo.LineRing
