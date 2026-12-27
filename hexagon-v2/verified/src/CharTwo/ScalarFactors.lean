import CharTwo.ScalarTensor
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Factorization tests over nonreduced coefficient algebras

A point transferred along a second embedding of the geometric field
can be tested against nilpotents using any factorization through a
reduced parameter algebra over the first embedding. The left tensor
factor can also be precomposed with a field automorphism.
-/
namespace CharTwo.Scalar
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L C R : Type} [Field K] [Field L] [Algebra K L] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra L R] [Algebra K R]

def Factors (g : L →ₐ[K] R) (p : C →ₐ[K] L) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra L S) (_ : Algebra K S) (_ : IsScalarTower K L S)
    (_ : IsReduced S) (q : C →ₐ[K] S) (u : S →ₐ[L] R), ∀ x, u (q x) = g (p x)

namespace Factors
variable {g : L →ₐ[K] R} {p : C →ₐ[K] L}

theorem of_extended {S : Type} [CommRing S] [Algebra L S] [IsReduced S]
    (q : L ⊗[K] C →ₐ[L] S) (u : S →ₐ[L] R)
    (he : ∀ x, u (q ((1 : L) ⊗ₜ[K] x)) = g (p x)) : Factors g p := by
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Scalar.restrict L q,u,he⟩

theorem kill (h : Factors g p) (f : L →ₐ[K] R) (σ : L ≃ₐ[K] L)
    (hf : ∀ c, algebraMap L R (σ c) = f c) {z : L ⊗[K] C} (hz : IsNilpotent z) :
    productMap f (g.comp p) z = 0 := by
  obtain ⟨S,_,_,_,_,_,q,u,he⟩ := h
  let l := (IsScalarTower.toAlgHom K L S).comp σ.toAlgHom
  have hu (x : L ⊗[K] C) : productMap f (g.comp p) x = u (productMap l q x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul c x =>
      rw [productMap_apply_tmul,productMap_apply_tmul,map_mul,he]
      change _ = u (algebraMap L S (σ c)) * _
      rw [u.commutes,hf]
      rfl
  rw [hu,(hz.map (productMap l q)).eq_zero,map_zero]

end Factors
end
end CharTwo.Scalar
