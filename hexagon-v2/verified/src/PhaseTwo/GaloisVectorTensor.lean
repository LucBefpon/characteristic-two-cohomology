import PhaseTwo.GaloisVectorRise

/-! # Coaction targets over an intermediate field and over the splitting field -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace Label
open GaloisAction TensorProduct.AlgebraTensorModule
variable (F : IntermediateField K E)
open CharTwo.AffineGroup HeightField
variable {A : Type} [CommRing A] [Algebra K A]

variable {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module E N]
    (e : E ⊗[F] M ≃ₗ[E] N)

/-- Compare a base-changed coaction target with its model over E. -/
def tensorEquiv (A : Type) [CommRing A] [Algebra K A] :
    E ⊗[F] (M ⊗[F] (F ⊗[K] A)) ≃ₗ[E] N ⊗[E] (E ⊗[K] A) :=
  (distribBaseChange F E M (F ⊗[K] A)).trans
    (TensorProduct.congr e (cancelBaseChange K F E E A))

theorem tensorEquiv_tmul (c : E) (x : M) (a : F ⊗[K] A) :
    tensorEquiv F e A (c ⊗ₜ[F] (x ⊗ₜ[F] a)) = e (c ⊗ₜ[F] x) ⊗ₜ[E] rise F a := rfl

theorem tensorEquiv_ambient (x : F ⊗[K] R) (a : F ⊗[K] A) :
    tensorEquiv F (cancelBaseChange K F E E R) A ((1:E) ⊗ₜ[F] (x ⊗ₜ[F] a)) =
      rise F x ⊗ₜ[E] rise F a := rfl

/-- Naturality in the representation coordinate. -/
theorem tensorEquiv_map (f : M →ₗ[F] F ⊗[K] R) (g : N →ₗ[E] E ⊗[K] R)
    (hf : ∀ x, g (e ((1:E) ⊗ₜ[F] x)) = rise F (f x))
    (z : M ⊗[F] (F ⊗[K] A)) :
    TensorProduct.map g LinearMap.id (tensorEquiv F e A ((1:E) ⊗ₜ[F] z)) =
      tensorEquiv F (cancelBaseChange K F E E R) A
        ((1:E) ⊗ₜ[F] TensorProduct.map f LinearMap.id z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul x a =>
    rw [tensorEquiv_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,tensorEquiv_ambient,hf]
    rfl

end Label
end
end PhaseTwo.GaloisBlock
