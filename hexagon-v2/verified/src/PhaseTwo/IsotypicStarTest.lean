import PhaseTwo.IsotypicStarChange
import PhaseTwo.FrobeniusActionNatural
import PhaseTwo.CartanStarTower

/-! # Geometric vectors in a rational representation of a Frobenius twist -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isotypic FrobeniusAction
variable {K A M L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A}
    (V : H.frobeniusTwist.Representation M) [Field L] [Algebra K L]

def test (L : Type) [Field L] [Algebra K L] :
    (H.extendField L).Point L →* Module.End L (L ⊗[K] M) :=
  (V.onTest L).comp (H.relativeFrobenius.point.comp (H.restrictPoint L L).toMonoidHom)

theorem test_apply (g : (H.extendField L).Point L) (x : L ⊗[K] M) :
    test V L g x = V.onTest L (H.relativeFrobenius.point (H.restrictPoint L L g)) x := rfl

theorem test_ne (g : (H.extendField L).Point L) {x : L ⊗[K] M} (hx : x ≠ 0) :
    test V L g x ≠ 0 := by
  intro h
  apply hx
  have he := congrArg (test V L g⁻¹) h
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at he

omit [CharP K 2] in
theorem permute_smul (σ : L ≃ₐ[K] L) (c : L) (x : L ⊗[K] M) :
    σ.toLinearMap.rTensor _ (c • x) = σ c • σ.toLinearMap.rTensor _ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul a x =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
      TensorProduct.smul_tmul',smul_eq_mul]
    exact congrArg (fun z => z ⊗ₜ[K] x) (map_mul σ c a)

theorem transfer_test (σ : L ≃ₐ[K] L) (g : (H.extendField L).Point L)
    (x : L ⊗[K] M) :
    test V L (Geometric.transfer H σ.toAlgHom g) (σ.toLinearMap.rTensor _ x) =
      σ.toLinearMap.rTensor _ (test V L g x) := by
  rw [test_apply,test_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [LinearMap.rTensor_tmul,Representation.onTest_tmul,Representation.onTest_tmul,permute_smul]
    apply congrArg (σ c • ·)
    generalize V.coact x = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul y a =>
      rw [Representation.specialize_tmul,Representation.specialize_tmul,LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,Hom.point_eval,Hom.point_eval,
        H.restrictPoint_eval,H.restrictPoint_eval,Geometric.transfer_eval]
      rfl

variable {V} {E N : Type} [Field E] [Algebra K E] [CharP E 2] [Algebra E L]
    [IsScalarTower K E L] [AddCommGroup N] [Module E N] [Algebra.FiniteType K A]
    {W : (H.extendField E).frobeniusTwist.Representation N}
    {r : H.Smooth} (p : Change (baseIso (G := H) E r) V W)

theorem test_change (g : ((H.extendField E).extendField L).Point L) (x : L ⊗[K] M) :
    test W L g (layerIso p L x) =
      layerIso p L (test V L ((H.towerIso E L).inv.point g) x) := by
  rw [test_apply,test_apply,layer_test,baseIso_point,
    ← H.towerIso_point E L ((H.towerIso E L).inv.point g),(H.towerIso E L).hom_point]

end
end PhaseTwo.IsotypicStar
