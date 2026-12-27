import PhaseTwo.IsotypicSystem
import PhaseTwo.IsotypicCorner

/-! # Galois conjugation restricts to a semilinear bijection between corners -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {j : J.Isomorphism (H.extendField E)}
open HeightField
variable {R : Type} [CommRing R] [Algebra K R]
namespace Change
open GaloisAction
variable (p : Change j V W) (b : R ≃ₗ[K] M)
variable (d : Columns W I) [Finite I]

theorem transform_projector (σ : E ≃ₐ[K] E) (i : I) :
    p.transform b σ (d.p i) = d.p ((p.system b d).move σ i) := by
  change (p.model b).conj (conjugate σ ((p.system b d).pr i)) = _
  rw [(p.system b d).conjugate_pr]
  exact (p.model b).conj_conj_symm _

theorem transform_corner (σ : E ≃ₐ[K] E) (i : I) (T : d.corner i) :
    p.transform b σ T.val ∈ d.corner ((p.system b d).move σ i) := by
  refine ⟨p.transform_rational b σ T.property.1,?_⟩
  rw [← p.transform_projector,← p.transform_comp,T.property.2]

theorem transform_back (σ : E ≃ₐ[K] E) (i : I) (T : d.corner ((p.system b d).move σ i)) :
    p.transform b σ⁻¹ T.val ∈ d.corner i := by
  have he := p.transform_corner b d σ⁻¹ _ T
  rwa [← (p.system b d).move_mul,inv_mul_cancel,(p.system b d).move_one] at he

def moveCorner (σ : E ≃ₐ[K] E) (i : I) :
    d.corner i ≃+ d.corner ((p.system b d).move σ i) where
  toFun T := ⟨_,p.transform_corner b d σ i T⟩
  invFun U := ⟨_,p.transform_back b d σ i U⟩
  left_inv T := Subtype.ext (show p.transform b σ⁻¹ (p.transform b σ T.val) = T.val by
    rw [← p.transform_mul,inv_mul_cancel,p.transform_one])
  right_inv U := Subtype.ext (show p.transform b σ (p.transform b σ⁻¹ U.val) = U.val by
    rw [← p.transform_mul,mul_inv_cancel,p.transform_one])
  map_add' T U := Subtype.ext (by
    change p.transform b σ (T.val + U.val) = p.transform b σ T.val + p.transform b σ U.val
    rw [transform,map_add,conjugate_add,map_add]
    rfl)

theorem moveCorner_smul (σ : E ≃ₐ[K] E) (i : I) (c : E) (T : d.corner i) :
    p.moveCorner b d σ i (c • T) = σ c • p.moveCorner b d σ i T := by
  apply Subtype.ext
  change p.transform b σ (c • T.val) = σ c • p.transform b σ T.val
  rw [transform,map_smul,conjugate_smul,map_smul]
  rfl

theorem corner_finrank (σ : E ≃ₐ[K] E) (i : I) :
    Module.finrank E (d.corner ((p.system b d).move σ i)) =
      Module.finrank E (d.corner i) :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ (p.moveCorner b d σ i)
    σ.bijective (p.moveCorner_smul b d σ i)).symm

end Change
end
end PhaseTwo.Isotypic
