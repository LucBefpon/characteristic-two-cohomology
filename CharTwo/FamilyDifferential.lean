import CharTwo.FamilyFiber
import CharTwo.FamilyStrict

/-!
# The differential on Laurent polynomials

An involution preserving the adic filtration defines an algebra
involution on the extended Rees ring. A tangent involution gives the
unique k[t]-linear operator satisfying tΔ(a) = a + σa.
-/
namespace CharTwo.Symbol.Tangent
noncomputable section
open Family
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} (h : Tangent s m)


def linearInvolution (s : A →+* A) [Fixes K s] : A →ₐ[K] A :=
  ⟨s,Fixes.scalar⟩

include h in
theorem preserves : (filtration K (adic m)).Preserves (filtration K (adic m)) (linearInvolution K s) :=
  fun i _ hx => h.stable_pow (n := (-i).toNat) hx

def involution : Rees K (adic m) →ₐ[K] Rees K (adic m) := (h.preserves K).reesMap

theorem involution_coeff (x : Rees K (adic m)) (i : ℤ) :
    (h.involution K x).val.coeff i = s (x.val.coeff i) := (h.preserves K).coeff x i

theorem involution_sq (x : Rees K (adic m)) : h.involution K (h.involution K x) = x := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext i
  rw [involution_coeff,involution_coeff,h.involutive]

theorem involution_t : h.involution K (t K (adic m)) = t K (adic m) := by
  unfold t Increasing.parameter involution
  rw [Increasing.Preserves.reesMap_incl]
  apply congrArg
  exact Subtype.ext (map_one _)

theorem involution_scalar (p : Polynomial K) :
    h.involution K (algebraMap (Polynomial K) (Rees K (adic m)) p) =
      algebraMap (Polynomial K) (Rees K (adic m)) p := by
  have he : (h.involution K).comp (Polynomial.aeval (t K (adic m))) =
      Polynomial.aeval (t K (adic m)) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,Polynomial.aeval_X,h.involution_t K]
  exact DFunLike.congr_fun he p

variable [CharP A 2]

theorem transfer_dvd (x : Rees K (adic m)) : t K (adic m) ∣ x + h.involution K x := by
  apply ((filtration K (adic m)).parameter_dvd_iff _).mpr
  intro i
  change (x.val + (h.involution K x).val).coeff i ∈ m ^ (-(i-1)).toNat
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,involution_coeff]
  exact Ideal.pow_le_pow_right (by omega : (-(i-1)).toNat ≤ (-i).toNat + 1)
    (h.raises (n := (-i).toNat) (x.property i))

private def quotient (x : Rees K (adic m)) : Rees K (adic m) :=
  (h.transfer_dvd K x).choose

private theorem multiply_quotient (x : Rees K (adic m)) :
    t K (adic m) * h.quotient K x = x + h.involution K x :=
  (h.transfer_dvd K x).choose_spec.symm

def operator : Rees K (adic m) →ₗ[Polynomial K] Rees K (adic m) where
  toFun := h.quotient K
  map_add' a b := by
    apply (filtration K (adic m)).parameter_regular
    change t K (adic m) * _ = t K (adic m) * _
    rw [mul_add,multiply_quotient,multiply_quotient,multiply_quotient,map_add,add_add_add_comm]
  map_smul' r a := by
    apply (filtration K (adic m)).parameter_regular
    change t K (adic m) * h.quotient K (r • a) = t K (adic m) * (r • h.quotient K a)
    rw [h.multiply_quotient K,mul_smul_comm,h.multiply_quotient K,smul_add,
      Algebra.smul_def r a,map_mul,involution_scalar,Algebra.smul_def]

theorem multiply_operator (x : Rees K (adic m)) :
    t K (adic m) * h.operator K x = x + h.involution K x :=
  h.multiply_quotient K x

theorem operator_coeff (x : Rees K (adic m)) (i : ℤ) :
    (h.operator K x).val.coeff i = transfer s (x.val.coeff (i+1)) := by
  have he := congrArg (fun y : Rees K (adic m) => y.val.coeff (i+1)) (h.multiply_operator K x)
  change (t K (adic m) * _).val.coeff (i+1) =
    (x.val+(h.involution K x).val).coeff (i+1) at he
  rwa [Increasing.parameter_coeff,add_sub_cancel_right,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,involution_coeff] at he

theorem operator_sq (x : Rees K (adic m)) : h.operator K (h.operator K x) = 0 := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext i
  rw [operator_coeff,operator_coeff,transfer_sq h.involutive]
  rfl

end
end CharTwo.Symbol.Tangent
