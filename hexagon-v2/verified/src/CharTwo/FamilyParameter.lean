import CharTwo.IncreasingMap
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The parameter of a Rees algebra

The ambient algebra is the Laurent algebra over the original ring.
We use exponents as indices, so a decreasing filtration contributes
its order-q ideal at exponent -q.
-/
namespace CharTwo.Increasing
noncomputable section
open AddMonoidAlgebra
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  (J : Increasing K R)


def parameter : J.rees := J.toIndexedAlgebra.incl 1 ⟨1,J.mono zero_le_one J.one⟩

theorem parameter_val : J.parameter.val = single 1 1 := rfl

theorem parameter_coeff (a : J.rees) (j : ℤ) :
    (J.parameter * a).val.coeff j = a.val.coeff (j-1) := by
  change (single 1 1 * a.val).coeff j = _
  exact (congrArg (single (1 : ℤ) 1 * a.val).coeff (by omega : j = 1+(j-1))).trans
    ((coeff_single_mul_add a.val 1 1 (j-1)).trans (one_mul _))

theorem parameter_regular : Function.Injective (fun a : J.rees => J.parameter * a) := by
  intro a b hab
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext i
  have he := congrArg (fun p : J.rees => p.val.coeff (i+1)) hab
  dsimp only at he
  simpa only [J.parameter_coeff,add_sub_cancel_right] using he

theorem parameter_mul_incl (i : ℤ) (x : J.space i) :
    J.parameter * J.toIndexedAlgebra.incl i x =
    J.toIndexedAlgebra.incl (1+i) ⟨x.val,J.mono (by omega : i ≤ 1+i) x.prop⟩ := by
  apply Subtype.ext
  change single 1 1 * single i x.val = single (1+i) x.val
  rw [single_mul_single,one_mul]

/-- The previous-step ideal is principal, even if the filtration has
infinitely many nonzero terms in both directions. -/
theorem parameter_dvd_iff (a : J.rees) : J.parameter ∣ a ↔ a ∈ J.shift := by
  constructor
  · rintro ⟨b,rfl⟩ i
    rw [J.parameter_coeff]
    exact b.property _
  · intro ha
    let b : AddMonoidAlgebra R ℤ := single (-1) 1 * a.val
    have hb (i : ℤ) : b.coeff i = a.val.coeff (i+1) :=
      (congrArg b.coeff (by omega : i = -1+(i+1))).trans
        ((coeff_single_mul_add a.val 1 (-1) (i+1)).trans (one_mul _))
    have hm : b ∈ J.rees := by
      intro i
      rw [hb]
      simpa only [add_sub_cancel_right] using ha (i+1)
    refine ⟨⟨b,hm⟩,?_⟩
    apply Subtype.ext
    change a.val = single 1 1 * (single (-1) 1 * a.val)
    rw [← mul_assoc,single_mul_single,add_neg_cancel,mul_one,← one_def,one_mul]

theorem proj_zero_iff (a : J.rees) : J.proj a = 0 ↔ J.parameter ∣ a := by
  rw [J.parameter_dvd_iff,proj,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]

instance polynomialAlgebra : Algebra (Polynomial K) J.rees :=
  (Polynomial.aeval J.parameter).toRingHom.toAlgebra

theorem scalar_polynomial (p : Polynomial K) :
    algebraMap (Polynomial K) J.rees p = Polynomial.aeval J.parameter p := rfl

instance polynomialTower : IsScalarTower K (Polynomial K) J.rees :=
  IsScalarTower.of_algebraMap_eq (fun c => (Polynomial.aeval_C J.parameter c).symm)

theorem polynomial_X (a : J.rees) : Polynomial.X (R := K) • a = J.parameter * a := by
  rw [Algebra.smul_def,J.scalar_polynomial,Polynomial.aeval_X]

theorem polynomial_C (c : K) (a : J.rees) : Polynomial.C c • a = c • a := by
  rw [Algebra.smul_def,J.scalar_polynomial,Polynomial.aeval_C,Algebra.smul_def]

end
end CharTwo.Increasing
