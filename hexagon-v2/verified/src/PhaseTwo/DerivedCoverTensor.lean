import PhaseTwo.DerivedCoverFrame
import CharTwo.VertexDensePoints
import CharTwo.VertexSchemeHom

/-!
# Testing tensor identities on a dense abstract group
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family
variable {X : Type} [Group X] {S : Subalgebra K (X → K)}

omit [Group X]
theorem eval_ext {a b : S} (h : ∀ x, eval S x a = eval S x b) : a = b :=
  Subtype.ext (funext h)

theorem tensor_ext {B : Type} [CommRing B] [Algebra K B]
    {s t : B ⊗[K] S}
    (h : ∀ x, Bar.FiniteGroup.slice (eval S x).toLinearMap s =
              Bar.FiniteGroup.slice (eval S x).toLinearMap t) : s = t := by
  apply slice_ext
  intro u
  apply eval_ext
  intro x
  exact (slice_exchange u (eval S x).toLinearMap s).symm.trans
    ((congrArg u (h x)).trans (slice_exchange _ _ _))

theorem test_slice {B : Type} [CommRing B] [Algebra K B]
    (φ : B →ₐ[K] K) (x : X) (s : B ⊗[K] S) :
    φ (Bar.FiniteGroup.slice (eval S x).toLinearMap s) = productMap φ (eval S x) s := by
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
  | tmul a b =>
    rw [Bar.FiniteGroup.slice_simple,map_smul,smul_eq_mul,productMap_apply_tmul]
    exact mul_comm _ _

theorem product_ext {s t : S ⊗[K] S} (h : ∀ x y, productMap (eval S x) (eval S y) s =
      productMap (eval S x) (eval S y) t) : s = t :=
  tensor_ext fun y => eval_ext fun x => (test_slice _ _ _).trans ((h x y).trans (test_slice _ _ _).symm)

theorem triple_ext {s t : S ⊗[K] (S ⊗[K] S)}
    (h : ∀ x y z, productMap (eval S x) (productMap (eval S y) (eval S z)) s =
                   productMap (eval S x) (productMap (eval S y) (eval S z)) t) : s = t := by
  refine Bar.FiniteGroup.slice_ext_right (M := S) (A := S ⊗[K] S) (s := s) (t := t) ?_
  intro φ
  apply eval_ext
  intro x
  have hh : slice (B:=S ⊗[K] S) (eval S x).toLinearMap s = slice (B:=S ⊗[K] S) (eval S x).toLinearMap t := by
    apply product_ext
    intro y z
    have he (u : S ⊗[K] (S ⊗[K] S)) :
        productMap (eval S y) (eval S z) (slice (B:=S ⊗[K] S) (eval S x).toLinearMap u) =
        productMap (eval S x) (productMap (eval S y) (eval S z)) u := by
      induction u using TensorProduct.inductionOn with
      | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
      | tmul a b => rw [slice_tmul,map_smul,smul_eq_mul,productMap_apply_tmul]; rfl
    rw [he,he,h]
  exact (slice_exchange (eval S x).toLinearMap φ s).trans
    ((congrArg φ hh).trans (slice_exchange _ _ _).symm)

theorem test_assoc (x y z : X) (s : (S ⊗[K] S) ⊗[K] S) :
    productMap (eval S x) (productMap (eval S y) (eval S z))
      ((Algebra.TensorProduct.assoc K K K S S S) s) =
    productMap (productMap (eval S x) (eval S y)) (eval S z) s := by
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
  | tmul a c =>
    induction a using TensorProduct.inductionOn with
    | add s t hs ht => rw [TensorProduct.add_tmul,map_add,map_add,map_add,hs,ht]
    | tmul a b => rw [assoc_tmul,productMap_apply_tmul,productMap_apply_tmul,
        productMap_apply_tmul,productMap_apply_tmul,mul_assoc]

theorem test_map {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : S →ₐ[K] B) (g : S →ₐ[K] C) (u : B →ₐ[K] K) (v : C →ₐ[K] K) (s : S ⊗[K] S) :
    productMap u v (Algebra.TensorProduct.map f g s) = productMap (u.comp f) (v.comp g) s := by
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
  | tmul a b => rw [Algebra.TensorProduct.map_tmul,productMap_apply_tmul,productMap_apply_tmul]; rfl

theorem test_product (f g : S →ₐ[K] S) (x : X) (s : S ⊗[K] S) :
    eval S x (productMap f g s) = productMap ((eval S x).comp f) ((eval S x).comp g) s := by
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
  | tmul a b => rw [productMap_apply_tmul,map_mul,productMap_apply_tmul]; rfl

end
end PhaseTwo.DerivedCover

