import PhaseTwo.MonoidFormLines
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # The algebra map from compatible rational generators -/
namespace PhaseTwo.MonoidForm
noncomputable section
open CharTwo AddMonoidAlgebra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {n : ℕ} {M : AddSubmonoid (Lattice n)}
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
  {e : R →+* AddMonoidAlgebra L M}
variable (h : Scalar.Extends K L e) (t : M →+ Additive Lˣ)
    (X : Multiplicative M →* R)
    (hx : ∀ m : M, e (X (.ofAdd m)) = single m (t m).toMul.val)

include h in
theorem basis (ht : ∀ m, Realized e m (t m)) :
    ∃ X : Multiplicative M →* R, ∀ m : M, e (X (.ofAdd m)) = single m (t m).toMul.val := by
  choose x hx using (show ∀ m, ∃ x : R, e x = single m (t m).toMul.val from ht)
  have ho : x 0 = 1 := by
    apply h.injective
    rw [hx,map_zero,map_one]
    rfl
  have hm (a b : M) : x (a+b) = x a * x b := by
    apply h.injective
    rw [hx,map_mul,hx,hx,map_add,single_mul_single]
    rfl
  exact ⟨{ toFun a := x a.toAdd, map_one' := ho, map_mul' a b := hm a.toAdd b.toAdd },hx⟩

include h hx in
theorem coefficient (z : AddMonoidAlgebra K M) (i : M) :
    (e (lift K R M X z)).coeff i = algebraMap K L (z.coeff i) * (t i).toMul.val := by
  classical
  induction z using AddMonoidAlgebra.induction_on with
  | of m =>
    rw [lift_of,hx]
    change _ = algebraMap K L ((single m (1:K)).coeff i) * _
    rw [coeff_single,coeff_single]
    by_cases hi : i = m
    · subst i
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same,map_one,one_mul]
    · rw [Finsupp.single_eq_of_ne hi,Finsupp.single_eq_of_ne hi,map_zero,zero_mul]
  | add a b ha hb =>
    rw [map_add,map_add,coeff_add,Finsupp.add_apply,ha,hb,coeff_add,Finsupp.add_apply,
      map_add,add_mul]
  | smul k a ha =>
    rw [map_smul,scalar_smul h,coeff_smul,Finsupp.smul_apply,ha,coeff_smul,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,map_mul,mul_assoc]

include h hx in
theorem injective : Function.Injective (lift K R M X) := by
  intro z w he
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  have hs := congrArg (fun r => (e r).coeff i) he
  change (e (lift K R M X z)).coeff i = (e (lift K R M X w)).coeff i at hs
  rw [coefficient h t X hx,coefficient h t X hx] at hs
  exact (algebraMap K L).injective (mul_right_cancel₀ (t i).toMul.ne_zero hs)

end
end PhaseTwo.MonoidForm
