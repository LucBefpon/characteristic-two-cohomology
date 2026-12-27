import PhaseTwo.BranchPowers
import CharTwo.Intersection

/-!
# Detecting a nonzero function via the invariant subalgebra

If every square belongs to a strongly F-regular subalgebra, every
nonzero function goes to 1 by an additive operator with scalar law
s(x^q y) = x² s(y). The target exponent 2 allows the whole algebra
to be nonnormal. Only the subalgebra is required to split.
-/
namespace PhaseTwo.Branch
open CharTwo PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

def Operator (e : ℕ) (s : R →+ R) : Prop := ∀ x y : R, s (x^(2^e)*y) = x^2 * s y

def Detects (R : Type) [CommRing R] : Prop :=
  ∀ c : R, c ≠ 0 → ∃ (e : ℕ) (s : R →+ R), Operator e s ∧ s c = 1

omit [Algebra K R] [Algebra K B] in
theorem detects_of_strong [IsDomain R] [CharP R 2] (j : B →+* R)
    (hj : Function.Injective j) (hs : ∀ x : R, ∃ a : B, j a = x^2)
    (h : StronglyFRegular B) : Detects R := by
  choose t ht using hs
  have ht0 (x y) : t (x + y) = t x + t y := by
    apply hj
    rw [map_add,ht,ht,ht]
    exact map_add (frobenius R 2) _ _
  have ht1 (x y) : t (x*y) = t x*t y := by
    apply hj
    rw [map_mul,ht,ht,ht,mul_pow]
  have ht2 (x : R) (n : ℕ) : t (x^n) = (t x)^n := by
    apply hj
    rw [map_pow,ht,ht,← pow_mul,← pow_mul,Nat.mul_comm]
  intro c hc
  have htc : t c ≠ 0 := by
    intro he
    exact pow_ne_zero 2 hc ((ht c).symm.trans ((congrArg j he).trans (map_zero _)))
  obtain ⟨e,σ,hσ,hc'⟩ := h.strong (t c) htc
  let s := j.toAddMonoidHom.comp (σ.comp (AddMonoidHom.mk' t ht0))
  refine ⟨e,s,?_,(congrArg j hc').trans (map_one _)⟩
  intro x y
  change j (σ (t (x^(2^e)*y))) = x^2 * j (σ (t y))
  rw [ht1,ht2,hσ,map_mul,ht]

omit [Algebra K R] in
theorem Operator.continuous [CharP R 2] [IsNoetherianRing R] {e : ℕ} {s : R →+ R}
    (h : Operator e s) (I : Ideal R) (n : ℕ) :
    ∃ m, ∀ a ∈ I^m, s a ∈ I^n := by
  let F := iterateFrobenius R 2 e
  have hle : I ≤ (I.map F).radical := fun _ ha => ⟨2^e,Ideal.mem_map_of_mem F ha⟩
  obtain ⟨q,hq⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Ideal.fg_of_isNoetherianRing I)
  refine ⟨q*n,fun a ha => ?_⟩
  have hm : a ∈ (I^n).map F := by
    rw [Ideal.map_pow]
    rw [pow_mul] at ha
    exact pow_le_pow_left' hq n ha
  have hm' := (put_map_iff (I^n) e a).mpr hm
  change s ((Push.put e).symm (Push.put e a)) ∈ I^n
  generalize Push.put e a = z at hm' ⊢
  refine Submodule.smul_induction_on hm' ?_ ?_
  · intro r hr x _
    obtain ⟨b,rfl⟩ := (Push.put e).surjective x
    rw [Push.smul_put,AddEquiv.symm_apply_apply,h,pow_two,mul_assoc]
    exact Ideal.mul_mem_right _ _ hr
  · intro a b ha hb
    rw [map_add,map_add]
    exact Submodule.add_mem _ ha hb

end
end PhaseTwo.Branch

