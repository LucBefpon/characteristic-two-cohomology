import PhaseTwo.MinorLaw

/-!
# A power obstruction over the rational function field

If X^m were a (2m)-th power, clearing the denominator and comparing
ordinary polynomial degrees would give an odd integer equal to an even
one. The argument includes powers of two divisible by four or higher.
-/
namespace PhaseTwo.Loop
noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 500000

abbrev Rational (K : Type) [Field K] := FractionRing K[X]

def variableUnit (K : Type) [Field K] : (Rational K)ˣ :=
  Units.mk0 (algebraMap K[X] (Rational K) X)
    ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (Rational K))).mpr X_ne_zero)

theorem variable_not_power {K : Type} [Field K] {m : ℕ} (hm : 0 < m) (b : Rational K) :
    (variableUnit K : Rational K)^m ≠ b^(2*m) := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective K[X] b
  let j := algebraMap K[X] (Rational K)
  have hq' := nonZeroDivisors.ne_zero hq
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have h₀ : j q ≠ 0 := (map_ne_zero_iff _ hj).mpr hq'
  intro h
  change j X ^ m = (j p / j q)^(2*m) at h
  rw [div_pow,eq_div_iff (pow_ne_zero _ h₀),← map_pow,← map_pow,← map_pow,← map_mul] at h
  have he := congrArg natDegree (hj h)
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hq'),
    natDegree_X_pow,natDegree_pow,natDegree_pow] at he
  have hpar : m * (1 + 2*q.natDegree) = m * (2*p.natDegree) := by
    calc
      _ = m + 2*m*q.natDegree := by ring
      _ = _ := he.trans (by ring)
  have := Nat.eq_of_mul_eq_mul_left hm hpar
  omega

end
end PhaseTwo.Loop
