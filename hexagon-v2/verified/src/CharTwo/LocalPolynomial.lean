import CharTwo.LocalEquivalence
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Adjoining polynomial variables with zero differential -/

namespace CharTwo.Local.Polynomial
noncomputable section
open MvPolynomial

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (I : Type) (D : Differential K B)

def coefficients : MvPolynomial I B ≃ₗ[K] ((I →₀ ℕ) →₀ B) :=
  AddMonoidAlgebra.coeffLinearEquiv K

/-- Apply the original differential to each coefficient. -/
def diff : MvPolynomial I B →ₗ[K] MvPolynomial I B :=
  (coefficients (K := K) (B := B) I).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap D.d.toLinearMap).comp (coefficients I).toLinearMap)

theorem coeff_diff (p : MvPolynomial I B) (a : I →₀ ℕ) :
    (diff I D p).coeff a = D.d (p.coeff a) := rfl

theorem diff_monomial (a : I →₀ ℕ) (c : B) :
    diff I D (monomial a c) = monomial a (D.d c) := by
  classical
  apply MvPolynomial.ext
  intro b
  rw [coeff_diff, coeff_monomial, coeff_monomial]
  split <;> simp

theorem diff_C (c : B) : diff I D (C c) = C (D.d c) := by
  rw [← monomial_zero', diff_monomial, monomial_zero']

theorem diff_X (i : I) : diff I D (X i) = 0 := by
  rw [X, diff_monomial, Derivation.map_one_eq_zero, map_zero]

theorem diff_one : diff I D 1 = 0 := by
  rw [← map_one (C : B →+* MvPolynomial I B), diff_C, Derivation.map_one_eq_zero, map_zero]

theorem diff_mul (p q : MvPolynomial I B) :
    diff I D (p*q) = p * diff I D q + q * diff I D p := by
  classical
  rw [mul_comm q (diff _ _ p)]
  apply MvPolynomial.ext
  intro a
  rw [coeff_diff, MvPolynomial.coeff_mul, map_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [D.product, coeff_diff, coeff_diff, mul_comm (q.coeff i.2)]

/-- Polynomial extension of a differential algebra. -/
def extension : Differential K (MvPolynomial I B) where
  d := { toLinearMap := diff I D
         map_one_eq_zero' := diff_one I D
         leibniz' := diff_mul I D }
  sq p := by
    apply MvPolynomial.ext
    intro a
    change (diff I D (diff I D p)).coeff a = 0
    rw [coeff_diff, coeff_diff, D.sq]

theorem extension_coeff (p : MvPolynomial I B) (a : I →₀ ℕ) :
    ((extension I D).d p).coeff a = D.d (p.coeff a) := rfl

theorem extension_C (c : B) : (extension I D).d (C c) = C (D.d c) := diff_C I D c

theorem extension_X (i : I) : (extension I D).d (X i) = 0 := diff_X I D i

theorem extension_monomial (a : I →₀ ℕ) (c : B) :
    (extension I D).d (monomial a c) = monomial a (D.d c) := diff_monomial I D a c

theorem cycle_iff (p : MvPolynomial I B) :
    p ∈ (extension I D).cycles ↔ ∀ a, p.coeff a ∈ D.cycles := by
  rw [Differential.mem_cycles]
  constructor
  · intro hp a
    rw [Differential.mem_cycles, ← extension_coeff, hp]
    rfl
  · intro hp
    exact MvPolynomial.ext _ _ (fun a => hp a)

end
end CharTwo.Local.Polynomial
