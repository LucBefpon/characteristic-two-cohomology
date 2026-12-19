import CharTwo.VertexDualityGenerator

/-!
# The graph equations of a polynomial presentation

Successively specializing any variables has exactly the expected kernel.
Thus their graph equations form a regular family in every order.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R]

def relation (x : ι → R) (i : ι) : MvPolynomial ι R := X i - C (x i)

variable (x : ι → R) [DecidableEq ι] (S : Finset ι)
def specialize : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval fun i => if i ∈ S then C (x i) else X i

theorem specialize_X (i : ι) :
    specialize x S (X i) = if i ∈ S then C (x i) else X i := aeval_X _ _

theorem specialize_C (a : R) : specialize x S (C a) = C a := aeval_C _ _

theorem specialize_kernel (p : MvPolynomial ι R) :
    specialize x S p = 0 ↔ p ∈ ideal (relation x) S := by
  let J := ideal (relation x) S
  let e := Ideal.Quotient.mk J
  have hq : e.comp (specialize x S).toRingHom = e := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change e (specialize x S (C a)) = _
      rw [specialize_C]
    intro i
    change e (specialize x S (X i)) = _
    rw [specialize_X]
    split
    · next h =>
      symm
      rw [← sub_eq_zero,← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,h,rfl⟩)
    rfl
  constructor
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change e p = 0
    exact (DFunLike.congr_fun hq p).symm.trans ((congrArg e h).trans (map_zero e))
  have hl : J ≤ RingHom.ker (specialize x S).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change specialize x S (X i - C (x i)) = 0
    rw [map_sub,specialize_X,specialize_C,ite_eq_left (show i ∈ S from hi),sub_self]
  exact fun h => hl h

omit [DecidableEq ι] in
theorem relation_ne [Nontrivial R] (i : ι) : relation x i ≠ 0 := by
  intro he
  have h := congrArg (aeval (R := R) (fun i => x i + 1)) he
  rw [relation,map_sub,aeval_X,aeval_C,map_zero] at h
  change x i + 1 - x i = 0 at h
  rw [add_sub_cancel_left] at h
  exact one_ne_zero h

omit [DecidableEq ι] in
theorem relation_regular [IsDomain R] : Regular (relation x) := by
  classical
  intro S i hi t ht
  rw [←specialize_kernel,map_mul,relation,map_sub,specialize_X,specialize_C,
    ite_eq_right hi] at ht
  exact (specialize_kernel x S t).mp ((mul_eq_zero.mp ht).resolve_left (relation_ne x i))

omit [DecidableEq ι] in
theorem relation_kernel [Fintype ι] (p : MvPolynomial ι R) :
    aeval x p = 0 ↔ p ∈ ideal (relation x) Finset.univ := by
  classical
  have he : (specialize x Finset.univ).toRingHom = C.comp (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change specialize x Finset.univ (C a) = C (aeval x (C a))
      rw [specialize_C,aeval_C]
      rfl
    intro i
    change specialize x Finset.univ (X i) = C (aeval x (X i))
    rw [specialize_X,ite_eq_left (Finset.mem_univ _),aeval_X]
  rw [←specialize_kernel]
  have h : specialize x Finset.univ p = C (aeval x p) := DFunLike.congr_fun he p
  rw [h,←map_zero (C : R →+* MvPolynomial ι R),(C_injective _ _).eq_iff]

end
end CharTwo.Canonical.Ambient
