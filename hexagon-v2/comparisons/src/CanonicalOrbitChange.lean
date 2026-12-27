import CanonicalOrbitMatch

/-!
# Change of the perfect polynomial functional

Write g(x)=f(bx). The Cartier operators satisfy b C_g(x)=C_f(bx).
After squaring, the same relation holds with b² on the left. Passing
to the top commutator cancels one factor of b.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Injective
open PhaseTwo.ManuscriptVolume (Perfect)
open PhaseTwo.ManuscriptPicard (poly canonical)
open Commutator
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K R σ : Type} [Field K] [IsAlgClosed K] [CharP K 2]
    [CommRing R] [CharP R 2] [Fintype σ] [Algebra (MvPolynomial σ K) R]
    {f g : R →ₗ[MvPolynomial σ K] MvPolynomial σ K} {b : R} {D : ℕ}

theorem operator_change (hf : Perfect f) (hg : Perfect g)
    (h : ∀ z, g z = f (z*b)) (x : R) : b * operator hg x = operator hf (b*x) := by
  apply separates hf
  intro z
  rw [mul_left_comm z b, mul_comm b (z*_),← h,operator_spec,operator_spec,h]
  rw [mul_comm (x*z^2) b,mul_assoc]

theorem square_change (hf : Perfect f) (hg : Perfect g)
    (h : ∀ z, g z = f (z*b)) (x : R) :
    b^2 * squared (operator hg) x = squared (operator hf) (b*x) := by
  rw [squared_apply,squared_apply,← mul_pow,operator_change hf hg h]

omit [CharP R 2] [Algebra (MvPolynomial σ K) R] in
theorem iter_change {T V : R →+ R} (h : ∀ x, b^2 * V x = T (b*x)) (l : List R) (x : R) :
    b^2 * iter V l x = iter T l (b*x) := by
  induction l generalizing x with
  | nil => exact h x
  | cons z l ih =>
    rw [iter_cons,iter_cons,delta_apply,delta_apply,mul_sub,ih,mul_left_comm (b^2) z,ih,
      mul_left_comm b z]

omit [IsAlgClosed K] [CharP K 2] [CharP R 2] [Fintype σ] in
theorem change_unit (hf : Perfect f) (hg : Perfect g) (h : ∀ z, g z = f (z*b)) : IsUnit b := by
  obtain ⟨c,hc,_⟩ := hg f
  have hbc : b*c = 1 := by
    apply separates hf
    intro z
    rw [mul_one,mul_comm b c,← mul_assoc,mul_comm z c,← h,hc]
  exact ⟨⟨b,c,hbc,(mul_comm _ _).trans hbc⟩,rfl⟩

theorem symbol_change (hf : Perfect f) (hg : Perfect g)
    (h : ∀ z, g z = f (z*b)) (ho : Order (squared (operator hf)) D)
    (s : Fin D → R) : symbol (squared (operator hf)) D s =
      b * symbol (squared (operator hg)) D s := by
  apply (change_unit hf hg h).mul_right_inj.mp
  have hm := iter_change (square_change hf hg h) (dirs Finset.univ s) 1
  rw [mul_one,ho.formula,pow_two,mul_assoc] at hm
  exact hm.symm

#print axioms CanonicalOrbit.symbol_change

end CanonicalOrbit
