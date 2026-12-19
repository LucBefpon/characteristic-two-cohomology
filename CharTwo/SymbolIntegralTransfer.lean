import CharTwo.SymbolIntegralModel

/-!
# Transfer of universal coefficient identities

An integral sum of products of two coordinate functions with vector
coefficients can be tested on all rational points of the generic
fiber. Vanishing there forces vanishing on every pair of points in
the special fiber. Laurent coefficient tests separate the factors one
at a time, so this argument needs no flatness theorem for tensor products.
-/
namespace CharTwo.Symbol.Integral.Model
noncomputable section
set_option autoImplicit false

variable {K L V A ι J Γ : Type} [Field K] [AddCommGroup L] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup A] [Module K A] (D : Model K L V A ι)
  (E : V →ₗ[ℚ] (Γ → ℚ)) (hE : Function.Injective E)
  (s : Finset J) (x y z : J → L)

include hE in
theorem transfer_one (h : ∀ g, ∑ j ∈ s, E (D.q (x j)) g • D.q (y j) = 0)
    (e : A →ₗ[K] K) : ∑ j ∈ s, e (D.red (x j)) • D.red (y j) = 0 := by
  apply D.redTest
  funext i
  have hi : ∑ j ∈ s, D.coeff (y j) i • x j = 0 := by
    apply D.inj
    apply hE
    funext g
    have ht := congrArg (fun v => D.generic v i) (h g)
    simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
      D.qCoeff,map_zero,Finsupp.zero_apply] at ht
    simp only [map_sum,map_zsmul,Finset.sum_apply,zsmul_eq_mul,Pi.mul_apply,Pi.intCast_apply,map_zero,Pi.zero_apply]
    exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans ht
  have he := congrArg (fun a => e (D.red a)) hi
  simp only [map_sum,map_zsmul,zsmul_eq_mul,map_zero] at he
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    D.redCoeff,map_zero,Pi.zero_apply]
  exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans he

include hE in
theorem transfer_two (h : ∀ g t, ∑ j ∈ s, (E (D.q (x j)) g * E (D.q (y j)) t) • D.q (z j) = 0)
    (e f : A →ₗ[K] K) :
    ∑ j ∈ s, (e (D.red (x j)) * f (D.red (y j))) • D.red (z j) = 0 := by
  apply D.redTest
  funext i
  have hi (g : Γ) : ∑ j ∈ s, E (D.q (x j)) g • D.q (D.coeff (z j) i • y j) = 0 := by
    apply hE
    funext t
    have ht := congrArg (fun v => D.generic v i) (h g t)
    simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
      D.qCoeff,map_zero,Finsupp.zero_apply] at ht
    simp only [map_sum,map_smul,map_zsmul,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,Pi.mul_apply,Pi.intCast_apply,
      smul_eq_mul,map_zero,Pi.zero_apply]
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans ht
    rw [mul_assoc,mul_comm (D.coeff (z j) i : ℚ)]
  have he := congrArg f (D.transfer_one E hE s x (fun j => D.coeff (z j) i • y j) hi e)
  simp only [map_sum,map_smul,map_zsmul,zsmul_eq_mul,smul_eq_mul,map_zero] at he
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    D.redCoeff,map_zero,Pi.zero_apply]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans he
  rw [mul_assoc,mul_comm (D.coeff (z j) i : K)]

end
end CharTwo.Symbol.Integral.Model
