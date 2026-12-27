import PhaseTwo.RepJetOpen

/-!
# Base change of a splitting of a ring map

We only require preservation of one and scalar multiplication for the
resulting function on the tensor product.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {R S A D T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing D] [CommRing T]
open scoped TensorProduct

theorem tensor_retraction (f : R →+* S) (g : R →+* A)
    (s : A →+ R) (hs : s 1 = 1) (hl : ∀ x y, s (g x * y) = x * s y) :
    ∃ (D : Type) (_ : CommRing D) (i : A →+* D) (j : S →+* D) (e : D → S),
      (∀ r, j (f r) = i (g r)) ∧ e 1 = 1 ∧ ∀ b d, e (j b * d) = b * e d := by
  let := f.toAlgebra
  let := g.toAlgebra
  let p : A →ₗ[R] R := { s with map_smul' := hl }
  let m : A →ₗ[R] S := (Algebra.linearMap R S).comp p
  let d := TensorProduct.lift ((LinearMap.mul R S).compl₂ m)
  let i : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  let j : S →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeLeft
  have hd (a : A) (b : S) : d (b ⊗ₜ[R] a) = b * f (s a) := rfl
  refine ⟨S ⊗[R] A,inferInstance,i.toRingHom,j.toRingHom,d,
    fun r => (j.commutes r).trans (i.commutes r).symm,?_,?_⟩
  · change d ((1 : S) ⊗ₜ[R] (1 : A)) = 1
    rw [hd,hs,map_one,one_mul]
  intro b z
  change d ((b ⊗ₜ[R] (1 : A)) * z) = b * d z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => rw [mul_add,map_add,hz,hw,map_add,mul_add b]
  | tmul c a => rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,hd,hd,mul_assoc]


end PhaseTwo.Rep
