import CharTwo.LocalPairs

/-!
# Polynomial substitution squaring only the variables

Coefficients are fixed, so the substitution is injective over any
commutative coefficient ring, including one with nilpotents.
-/

namespace CharTwo.Local.Pairs
noncomputable section
open MvPolynomial
variable {I B : Type} [CommRing B]

def double (I B : Type) [CommRing B] : MvPolynomial I B →ₐ[B] MvPolynomial I B :=
  aeval (fun i => X i ^ 2)

theorem double_X (i : I) : double I B (X i) = X i ^ 2 := aeval_X _ _

theorem double_C (b : B) : double I B (C b) = C b := by rw [C_eq_algebraMap, AlgHom.commutes]

theorem double_monomial (a : I →₀ ℕ) (c : B) :
    double I B (monomial a c) = monomial (a+a) c := by
  rw [double, aeval_monomial, monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), ← pow_two, ← C_eq_algebraMap]
  congr 1
  rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun _ _ => by rw [← pow_mul, mul_comm, pow_mul]

theorem double_coeff (a : I →₀ ℕ) (p : MvPolynomial I B) :
    (double I B p).coeff (a+a) = p.coeff a := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add (double I B), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial b c =>
    have h : b+b = a+a ↔ b = a := by
      constructor
      · intro he
        ext i
        have hi := DFunLike.congr_fun he i
        rw [Finsupp.add_apply, Finsupp.add_apply] at hi
        omega
      · rintro rfl; rfl
    simp only [double_monomial, coeff_monomial, h]

theorem double_injective : Function.Injective (double I B) := by
  intro p q he
  exact MvPolynomial.ext _ _ fun a => by rw [← double_coeff a p, ← double_coeff a q, he]

end
end CharTwo.Local.Pairs
