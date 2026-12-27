import PhaseTwo.NormalOrbitScheme
import PhaseTwo.NormalOrbitChange
import PhaseTwo.NormalOrbitCell
import PhaseTwo.CartanStarTower

/-! # Geometric vectors in a rational representation over the ground field -/
namespace PhaseTwo.NormalOrbit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isotypic
variable {K A M L : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A}
    (V : H.Representation M) [Field L] [Algebra K L]

def test (L : Type) [Field L] [Algebra K L] :
    (H.extendField L).Point L →* Module.End L (L ⊗[K] M) :=
  (V.onTest L).comp (H.restrictPoint L L).toMonoidHom

theorem test_apply (g : (H.extendField L).Point L) (x : L ⊗[K] M) :
    test V L g x = V.onTest L (H.restrictPoint L L g) x := rfl

theorem test_ne (g : (H.extendField L).Point L) {x : L ⊗[K] M} (hx : x ≠ 0) :
    test V L g x ≠ 0 := by
  intro h
  apply hx
  have he := congrArg (test V L g⁻¹) h
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at he

theorem transfer_test (σ : L ≃ₐ[K] L) (g : (H.extendField L).Point L)
    (x : L ⊗[K] M) :
    test V L (Geometric.transfer H σ.toAlgHom g) (σ.toLinearMap.rTensor _ x) =
      σ.toLinearMap.rTensor _ (test V L g x) := by
  rw [test_apply,test_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [LinearMap.rTensor_tmul,Representation.onTest_tmul,Representation.onTest_tmul,Isotypic.Grouped.tensor_smul]
    apply congrArg (σ c • ·)
    generalize V.coact x = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul y a =>
      rw [Representation.specialize_tmul,Representation.specialize_tmul,LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,
        H.restrictPoint_eval,H.restrictPoint_eval,Geometric.transfer_eval]
      rfl

variable {V} {E N : Type} [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] [AddCommGroup N] [Module E N]
    {W : (H.extendField E).Representation N}
    (p : Change (identity (H.extendField E)) V W)

theorem test_change (g : ((H.extendField E).extendField L).Point L) (x : L ⊗[K] M) :
    test W L g (layerIso p L x) =
      layerIso p L (test V L ((H.towerIso E L).inv.point g) x) := by
  rw [test_apply,test_apply,layer_test]
  change _ = layerIso p L (V.onTest L (H.restrictPoint L L ((H.towerIso E L).inv.point g)) x)
  rw [
    ← H.towerIso_point E L ((H.towerIso E L).inv.point g),(H.towerIso E L).hom_point]
  rfl

end
end PhaseTwo.NormalOrbit
