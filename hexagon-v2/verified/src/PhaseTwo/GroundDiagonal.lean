import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # Rescaling the homogeneous components of a monoid algebra by a character -/
namespace PhaseTwo.GroundSection
noncomputable section
open AddMonoidAlgebra
set_option autoImplicit false
variable {L M : Type} [Field L] [AddCommMonoid M] (t : M →+ Additive Lˣ)

def monomials : Multiplicative M →* AddMonoidAlgebra L M where
  toFun i := single i.toAdd (t i.toAdd).toMul.val
  map_one' := by
    change single 0 (t 0).toMul.val = _
    rw [map_zero]
    rfl
  map_mul' i j := by
    change single (i.toAdd+j.toAdd) (t (i.toAdd+j.toAdd)).toMul.val = _
    rw [map_add,single_mul_single]
    rfl

def diagonal : AddMonoidAlgebra L M →ₐ[L] AddMonoidAlgebra L M :=
  lift L _ M (monomials t)

theorem diagonal_coeff (z : AddMonoidAlgebra L M) (i : M) :
    (diagonal t z).coeff i = z.coeff i * (t i).toMul.val := by
  classical
  induction z using AddMonoidAlgebra.induction_on with
  | of m =>
    rw [diagonal,lift_of]
    change (single m (t m).toMul.val).coeff i = (single m (1:L)).coeff i * _
    rw [coeff_single,coeff_single]
    by_cases hi : i = m
    · subst i
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same,one_mul]
    rw [Finsupp.single_eq_of_ne hi,Finsupp.single_eq_of_ne hi,zero_mul]
  | add a b ha hb =>
    rw [map_add,coeff_add,Finsupp.add_apply,ha,hb,coeff_add,Finsupp.add_apply,add_mul]
  | smul k a ha =>
    rw [map_smul,coeff_smul,Finsupp.smul_apply,ha,coeff_smul,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_assoc]

end
end PhaseTwo.GroundSection
