import PhaseTwo.CoverHopfIdentities

/-! # The descended affine group over the original field -/

namespace PhaseTwo.CoverHopf
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B R : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {i : R →ₐ[K] B}


namespace Data
variable (d : Data π i)

/-- The algebra R itself carries the descended Hopf structure. -/
def group : AffineGroup K R where
  Δ := d.delta
  ε := d.unit
  σ := d.antipode
  coassoc r := by
    apply triple d.extends_
    rw [assoc_tensor,d.delta_left,d.delta_right,d.delta_apply,Y.coassoc]
  counit_left r := by
    apply d.inj
    rw [coefficient_product i _ _ ((Algebra.ofId L B).comp Y.ε) (AlgHom.id L B)
      d.unit_coeff (fun _ => rfl),d.delta_apply,Y.counit_left]
  counit_right r := by
    apply d.inj
    rw [coefficient_product i _ _ (AlgHom.id L B) ((Algebra.ofId L B).comp Y.ε)
      (fun _ => rfl) d.unit_coeff,d.delta_apply,Y.counit_right]
  antipode r := by
    apply d.inj
    rw [coefficient_product i _ _ Y.σ (AlgHom.id L B) d.antipode_apply
      (fun _ => rfl),d.delta_apply,Y.antipode,i.commutes,IsScalarTower.algebraMap_apply K L B,
      d.unit_apply]

theorem pull_delta (z : A ⊗[K] A) :
    tensor (L := L) i (Algebra.TensorProduct.map d.pull d.pull z) =
      Algebra.TensorProduct.map π.pull π.pull (Scalar.tensor K L A A z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul,tensor_tmul,d.pull_apply,d.pull_apply,
      Scalar.tensor_tmul,Algebra.TensorProduct.map_tmul]

def cover : d.group.Hom H :=
  Hom.ofComul d.pull fun a => by
    apply (square d.extends_).injective
    change tensor (L := L) i (d.delta (d.pull a)) =
      tensor (L := L) i (Algebra.TensorProduct.map d.pull d.pull (H.Δ a))
    rw [d.delta_apply,d.pull_apply,π.comul,H.extendField_Δ,d.pull_delta]

theorem cover_pull (a : A) : i (d.cover.pull a) = π.pull (1 ⊗ₜ[K] a) := d.pull_apply a

end Data


end
end PhaseTwo.CoverHopf
