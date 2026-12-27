import PhaseTwo.ManuscriptLinearMinimalFamily

/-! # Homogeneity of each matrix and characteristic coefficient equation -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

/-- Use a formal scaling parameter, so projections also work over finite fields. -/
def stretch (K : Type) [Field K] (n : ℕ) : Poly n K →ₐ[K] Polynomial (Poly n K) :=
  evaluation K ((Polynomial.X : Polynomial (Poly n K)) • (glGenMatrix K n).map Polynomial.C)

omit [CharP K 2] in
theorem stretch_X (a : Fin n × Fin n) :
    stretch K n (MvPolynomial.X a) = Polynomial.X * Polynomial.C (MvPolynomial.X a) := by
  rw [stretch,evaluation,MvPolynomial.aeval_X]
  rfl

theorem stretch_eqn (q : Eqn n) :
    stretch K n (equation K q) =
      Polynomial.C (equation K q) * Polynomial.X ^ degree q := by
  rw [stretch,eval_eqn,expr_scale,← expr_map Polynomial.C]
  rfl

def piece (j : ℕ) (x : Poly n K) : Poly n K := (stretch K n x).coeff j

theorem piece_mul (x : Poly n K) (q : Eqn n) (j : ℕ) :
    piece j (x * equation K q) =
      if degree q ≤ j then piece (j-degree q) x * equation K q else 0 := by
  rw [piece,map_mul,stretch_eqn,← mul_assoc,Polynomial.coeff_mul_X_pow',
    mul_comm _ (Polynomial.C _),Polynomial.coeff_C_mul,mul_comm (equation K q)]
  rfl

theorem piece_self (q : Eqn n) :
    piece (degree q) (equation K q) = equation K q := by
  rw [piece,stretch_eqn,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
