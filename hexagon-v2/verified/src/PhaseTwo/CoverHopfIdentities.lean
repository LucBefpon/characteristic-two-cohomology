import PhaseTwo.CoverHopfMaps

/-! # Coefficient embeddings respect Hopf identities -/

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


theorem assoc_tensor (i : R →ₐ[K] B) (z : (R ⊗[K] R) ⊗[K] R) :
    Scalar.tmap L i (tensor (L := L) i) (Algebra.TensorProduct.assoc K K K R R R z) =
      Algebra.TensorProduct.assoc L L L B B B (Scalar.tmap L (tensor (L := L) i) i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul t z =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.add_tmul,map_add,map_add,map_add,map_add,hx,hy]
    | tmul x y => rw [assoc_tmul,Scalar.tmap_tmul,tensor_tmul,Scalar.tmap_tmul,
        tensor_tmul,assoc_tmul]

theorem coefficient_product (i : R →ₐ[K] B) (f g : R →ₐ[K] R) (s t : B →ₐ[L] B)
    (hf : ∀ r, i (f r) = s (i r)) (hg : ∀ r, i (g r) = t (i r)) (z : R ⊗[K] R) :
    i (productMap f g z) = productMap s t (tensor (L := L) i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x y => rw [tensor_tmul,productMap_apply_tmul,productMap_apply_tmul,map_mul,hf,hg]

namespace Data
variable (d : Data π i)

theorem delta_left (z : R ⊗[K] R) :
    Scalar.tmap L (tensor (L := L) i) i
      (Algebra.TensorProduct.map d.delta (AlgHom.id K R) z) =
    Algebra.TensorProduct.map Y.Δ (AlgHom.id L B) (tensor (L := L) i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul,Scalar.tmap_tmul,d.delta_apply,
      tensor_tmul,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,AlgHom.id_apply]

theorem delta_right (z : R ⊗[K] R) :
    Scalar.tmap L i (tensor (L := L) i)
      (Algebra.TensorProduct.map (AlgHom.id K R) d.delta z) =
    Algebra.TensorProduct.map (AlgHom.id L B) Y.Δ (tensor (L := L) i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul,Scalar.tmap_tmul,d.delta_apply,
      tensor_tmul,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,AlgHom.id_apply]

theorem unit_coeff (r : R) :
    i (((Algebra.ofId K R).comp d.unit) r) =
      ((Algebra.ofId L B).comp Y.ε) (i r) := by
  change i (algebraMap K R (d.unit r)) = algebraMap L B (Y.ε (i r))
  rw [i.commutes,IsScalarTower.algebraMap_apply K L B,d.unit_apply]

end Data


end
end PhaseTwo.CoverHopf
