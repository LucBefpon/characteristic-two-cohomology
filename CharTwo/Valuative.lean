import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The valuative test for integral dependence

Inside an arbitrary overfield, a maximal intermediate algebra excluding x
but containing its reciprocal is a valuation ring. For the key step choose
a common degree bound for expressions in y and 1/y. Substitution in the
two leading terms lowers this bound simultaneously.
-/
namespace CharTwo.Valuative
noncomputable section
set_option autoImplicit false
variable {R L : Type} [CommRing R] [Field L] [Algebra R L]

def powers (R : Type) [CommRing R] [Algebra R L] (y : L) (n : ℕ) : Submodule R L :=
  Submodule.span R ((fun i : ℕ => y ^ i) '' Set.Iic n)

theorem power_mem {i n : ℕ} (h : i ≤ n) (y : L) : y ^ i ∈ powers R y n :=
  Submodule.subset_span ⟨i,h,rfl⟩

theorem one_mem (y : L) (n : ℕ) : (1 : L) ∈ powers R y n := by
  simpa only [pow_zero] using power_mem (R := R) (Nat.zero_le n) y

theorem powers_mono (y : L) {m n : ℕ} (h : m ≤ n) : powers R y m ≤ powers R y n :=
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))

theorem bounded {x y : L} (h : x ∈ Algebra.adjoin R {y}) :
    ∃ n, x ∈ powers R y n := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,rfl⟩ := h
  refine ⟨p.natDegree,?_⟩
  change Polynomial.aeval y p ∈ _
  rw [Polynomial.aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (power_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _)

theorem integral_of_reciprocal {x : L} (h : x ∈ Algebra.adjoin R {x⁻¹}) :
    IsIntegral R x := by
  by_cases hx : x = 0
  · rw [hx]
    exact isIntegral_zero
  obtain ⟨n,hn⟩ := bounded h
  refine isIntegral_of_smul_mem_submodule (powers R x⁻¹ n) ?_
    (Submodule.fg_span ((Set.finite_Iic n).image _)) x ?_
  · intro he
    have := one_mem (R := R) x⁻¹ n
    rw [he,Submodule.mem_bot] at this
    exact one_ne_zero this
  intro z hz
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,rfl⟩ := hv
    change i ≤ n at hi
    change x * x⁻¹ ^ i ∈ _
    cases i with
    | zero => rwa [pow_zero,mul_one]
    | succ j =>
      rw [pow_succ',← mul_assoc,mul_inv_cancel₀ hx,one_mul]
      exact power_mem (by omega) _
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => rw [smul_comm]; exact Submodule.smul_mem _ a ha

variable {B : Subalgebra R L} {x y : L}

theorem kill_top {n : ℕ} (hy : y ≠ 0) (h : x ∈ powers B y⁻¹ (n+1)) :
    ∃ b : L, b ∈ B ∧ (x-b) * y^(n+1) ∈ powers B y n := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,rfl⟩ := hv
    change i ≤ n+1 at hi
    dsimp only
    cases i with
    | zero =>
      exact ⟨1,B.one_mem,by rw [pow_zero,sub_self,zero_mul]; exact Submodule.zero_mem _⟩
    | succ i =>
      refine ⟨0,B.zero_mem,?_⟩
      rw [sub_zero,show n+1 = i+1+(n-i) by omega,pow_add y (i+1) (n-i),inv_pow,← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hy),one_mul]
      exact power_mem (by omega) _
  | zero => exact ⟨0,B.zero_mem,by rw [sub_zero,zero_mul];exact Submodule.zero_mem _⟩
  | add u v _ _ hu hv =>
    obtain ⟨b,hb,he⟩ := hu
    obtain ⟨c,hc,hf⟩ := hv
    refine ⟨b+c,B.add_mem hb hc,?_⟩
    rw [add_sub_add_comm,add_mul]
    exact Submodule.add_mem _ he hf
  | smul a v _ hv =>
    obtain ⟨b,hb,he⟩ := hv
    refine ⟨a • b, B.mul_mem a.property hb,?_⟩
    rw [← smul_sub,smul_mul_assoc]
    exact Submodule.smul_mem _ a he

theorem lower {n : ℕ} (hx : x ≠ 0) (hi : x⁻¹ ∈ B) (hy : y ≠ 0)
    (h : x ∈ powers B y (n+1)) (h' : x ∈ powers B y⁻¹ (n+1)) :
    x ∈ powers B y n := by
  obtain ⟨b,hb,he⟩ := kill_top hy h'
  have scale (c : L) (hc : c ∈ B) (z : L) (hz : z ∈ powers B y n) :
      c*z ∈ powers B y n := (powers B y n).smul_mem (⟨c,hc⟩ : B) hz
  have hs (z : L) (hz : z ∈ powers B y (n+1)) :
      (1-x⁻¹*b)*z ∈ powers B y n := by
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,hi',rfl⟩ := hv
      change i ≤ n+1 at hi'
      rcases hi'.eq_or_lt with rfl | hl
      · have h1 := scale _ hi _ he
        rwa [← mul_assoc,mul_sub,inv_mul_cancel₀ hx] at h1
      exact scale _ (B.sub_mem B.one_mem (B.mul_mem hi hb)) _ (power_mem (by omega) _)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ha
  have hf := Submodule.add_mem _ (hs x h) (scale _ hb _ (one_mem y n))
  rwa [sub_mul,one_mul,mul_right_comm x⁻¹,inv_mul_cancel₀ hx,one_mul,mul_one,sub_add_cancel] at hf

theorem both {n : ℕ} (hx : x ≠ 0) (hi : x⁻¹ ∈ B) (hy : y ≠ 0)
    (h : x ∈ powers B y n) (h' : x ∈ powers B y⁻¹ n) : x ∈ B := by
  induction n with
  | zero =>
    have hle : powers B y 0 ≤ (⊥ : Subalgebra (↥B) L).toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change y^i ∈ _
      rw [Nat.eq_zero_of_le_zero hi,pow_zero]
      exact Subalgebra.one_mem _
    obtain ⟨a,ha⟩ := (Algebra.mem_bot.mp (hle h))
    exact ha ▸ a.property
  | succ n ih =>
    exact ih (lower hx hi hy h h') (lower hx hi (inv_ne_zero hy) h' (by rwa [inv_inv]))

theorem maximal (h : ¬ IsIntegral R x) :
    ∃ B : Subalgebra R L, x⁻¹ ∈ B ∧ Maximal (fun D : Subalgebra R L => x ∉ D) B := by
  let S := {D : Subalgebra R L | x ∉ D}
  have init : Algebra.adjoin R {x⁻¹} ∈ S := fun he => h (integral_of_reciprocal he)
  have ub : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ D ∈ S, ∀ z ∈ c, z ≤ D := by
    intro c hc hchain y hy
    let D : Subalgebra R L := {
      carrier := {u | ∃ C ∈ c, u ∈ C}
      one_mem' := ⟨y,hy,y.one_mem⟩
      zero_mem' := ⟨y,hy,y.zero_mem⟩
      algebraMap_mem' a := ⟨y,hy,y.algebraMap_mem a⟩
      add_mem' := by
        rintro a b ⟨C,hC,ha⟩ ⟨E,hE,hb⟩
        obtain ⟨P,hP,h₁,h₂⟩ := hchain.directedOn C hC E hE
        exact ⟨P,hP,P.add_mem (h₁ ha) (h₂ hb)⟩
      mul_mem' := by
        rintro a b ⟨C,hC,ha⟩ ⟨E,hE,hb⟩
        obtain ⟨P,hP,h₁,h₂⟩ := hchain.directedOn C hC E hE
        exact ⟨P,hP,P.mul_mem (h₁ ha) (h₂ hb)⟩ }
    refine ⟨D,?_,fun z hz _ hu => ⟨z,hz,hu⟩⟩
    rintro ⟨C,hC,he⟩
    exact hc hC he
  obtain ⟨B,hB,hm⟩ := zorn_le_nonempty₀ S ub _ init
  exact ⟨B,hB (Algebra.subset_adjoin (Set.mem_singleton _)),hm⟩

theorem adjoin_of_maximal (hm : Maximal (fun D : Subalgebra R L => x ∉ D) B)
    (hy : y ∉ B) : x ∈ Algebra.adjoin B {y} := by
  by_contra hn
  let D := (Algebra.adjoin B {y}).restrictScalars R
  have hle : B ≤ D := fun z hz => (Algebra.adjoin B {y}).algebraMap_mem ⟨z,hz⟩
  exact hy (hm.le_of_ge hn hle (Algebra.subset_adjoin (Set.mem_singleton _)))

set_option maxHeartbeats 700000 in
theorem valuation_of_maximal (hi : x⁻¹ ∈ B)
    (hm : Maximal (fun D : Subalgebra R L => x ∉ D) B) (y : L) : y ∈ B ∨ y⁻¹ ∈ B := by
  by_contra! hn
  have hx : x ≠ 0 := fun he => hm.1 (he.symm ▸ B.zero_mem)
  have hy : y ≠ 0 := fun he => hn.1 (he.symm ▸ B.zero_mem)
  obtain ⟨m,h⟩ := bounded (R := ↥B) (y := y) (adjoin_of_maximal hm hn.1)
  obtain ⟨n,h'⟩ := bounded (R := ↥B) (y := y⁻¹) (adjoin_of_maximal hm hn.2)
  exact hm.1 (both (B := B) (n := max m n) hx hi hy (powers_mono (R := ↥B) y (le_max_left m n) h)
    (powers_mono (R := ↥B) y⁻¹ (le_max_right m n) h'))

/-- It suffices to test valuation rings in this particular ambient field,
even when its transcendence degree over the base is positive. -/
theorem integral (h : ∀ B : Subalgebra R L, (∀ y : L, y ∈ B ∨ y⁻¹ ∈ B) → x ∈ B) :
    IsIntegral R x := by
  by_contra hn
  obtain ⟨B,hi,hm⟩ := maximal hn
  exact hm.1 (h B (valuation_of_maximal hi hm))

end
end CharTwo.Valuative
