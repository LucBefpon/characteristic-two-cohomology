import PhaseTwo.IntegrationCoverScalar

/-! # Formation of the parameter space commutes with arbitrary field extension -/
namespace PhaseTwo.IntegrationCover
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
attribute [local instance] LineRing.polynomial_reduced
variable (red : G.Reductive)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable [Algebra K (Coord (red.extendField L))] [IsScalarTower K L (Coord (red.extendField L))]

theorem scalar_extends : Scalar.Extends K L (scalar red L).toRingHom := by
  let := domain (red.extendField L)
  let := tensor_reduced red L
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  let j := G.scalarCone_extends L red.smooth
  let i : Coord red →ₐ[K] L ⊗[K] Coord red := Algebra.TensorProduct.includeRight
  let y := FieldTest.lift j (i.comp (projection red))
  have ey : j.point y = i.comp (projection red) :=
    (FieldTest.points j).symm_apply_apply _
  have hl : ∃! q, Paired (red.extendField L) (LineRing.ray y) q := by
    apply (LineRing.exists_base red y).mp
    rw [ey]
    have h := LineRing.mapped red _ (paired red) i
    exact ⟨_,h,fun _ hu => hu.right h⟩
  obtain ⟨v,hv,_⟩ := (lift_iff (red.extendField L) y).mpr hl
  let u := Scalar.extend L (scalar red L)
  have hvi : (v.restrictScalars K).comp (scalar red L) = i := by
    apply unique red
    apply AlgHom.ext
    intro a
    change v (scalar red L (projection red a)) = _
    rw [scalar_projection,← AlgHom.comp_apply,hv]
    exact FieldTest.lift_apply j _ a
  have vu : v.comp u = AlgHom.id L _ := by
    apply Scalar.ext L
    intro b
    rw [AlgHom.comp_apply,show u _ = scalar red L b from Scalar.extend_one L _ b]
    exact DFunLike.congr_fun hvi b
  have uv : u.comp v = AlgHom.id L _ := by
    apply unique (red.extendField L)
    rw [AlgHom.comp_assoc,hv,AlgHom.id_comp]
    apply FieldTest.ext j
    intro a
    rw [AlgHom.comp_apply,show y _ = i (projection red a) from FieldTest.lift_apply j _ a]
    exact (Scalar.extend_one L (scalar red L) _).trans (scalar_projection red L a)
  exact ⟨AlgEquiv.ofAlgHom u v uv vu,Scalar.extend_one L (scalar red L)⟩

end
end PhaseTwo.IntegrationCover
