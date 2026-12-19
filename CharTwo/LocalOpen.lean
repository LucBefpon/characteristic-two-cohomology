import CharTwo.LocalComponent

/-!
# Reducedness in a neighborhood

A localization is reduced exactly when all global nilpotents die
there. In a Noetherian ring a single element outside the point kills
the entire kernel of localization.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false

variable {R : Type} [CommRing R] (M : Ideal R) [M.IsPrime]

theorem reduced_at_iff :
    IsReduced (Localization.AtPrime M) ↔ nilradical R ≤ atKernel M := by
  let S := Localization.AtPrime M
  let φ := algebraMap R S
  constructor
  · intro h x hx
    exact ((mem_nilradical.mp hx).map φ).eq_zero
  · intro h
    constructor
    intro z hz
    obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj M.primeCompl z
    change z * φ s.val = φ a at he
    have hn : IsNilpotent (φ a) := by
      obtain ⟨n,hn⟩ := hz
      exact ⟨n,by rw [← he, mul_pow, hn, zero_mul]⟩
    obtain ⟨n,hn⟩ := hn
    rw [← map_pow] at hn
    obtain ⟨b,hb,hba⟩ := (atKernel_iff M (a^n)).mp hn
    have hnu : IsNilpotent (b*a) := by
      refine ⟨n+1, ?_⟩
      rw [mul_pow, pow_succ, pow_succ, ← mul_assoc, mul_assoc (b^n) b (a^n), hba,
        mul_zero, zero_mul]
    have hzero : φ (b*a) = 0 := h (mem_nilradical.mpr hnu)
    rw [map_mul, ← he] at hzero
    have hu : IsUnit (φ b) := IsLocalization.map_units S (⟨b,hb⟩ : M.primeCompl)
    have hv : IsUnit (φ s.val) := IsLocalization.map_units S s
    exact hv.mul_left_eq_zero.mp (hu.mul_right_eq_zero.mp hzero)

theorem atKernel_annihilator [IsNoetherianRing R] :
    ∃ b ∉ M, ∀ a ∈ atKernel M, b*a = 0 := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (atKernel M)
  have ha (a : R) (h : a ∈ s) : ∃ b ∉ M, b*a = 0 :=
    (atKernel_iff M a).mp (hs ▸ Submodule.subset_span (s := (s : Set R)) h)
  let b (a : R) := if h : a ∈ s then (ha a h).choose else 1
  have hb (a : R) (h : a ∈ s) : b a ∉ M ∧ b a * a = 0 := by
    simp only [b, dite_eq_left h]
    exact (ha a h).choose_spec
  let t := ∏ a ∈ s, b a
  refine ⟨t, ?_, ?_⟩
  · intro ht
    obtain ⟨a,h,he⟩ := Ideal.IsPrime.prod_mem_iff.mp ht
    exact (hb a h).1 he
  · intro a h
    rw [← hs] at h
    induction h using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem b (show a ∈ s from ha)
      rw [show t = b a * r from hr, mul_comm (b a), mul_assoc, (hb a ha).2, mul_zero]
    | zero => rw [mul_zero]
    | add a c _ _ ha hc => rw [mul_add, ha, hc, add_zero]
    | smul r a _ ha => rw [smul_eq_mul, mul_left_comm, ha, mul_zero]

theorem nil_annihilator [IsNoetherianRing R] [IsReduced (Localization.AtPrime M)] :
    ∃ b ∉ M, ∀ a : R, IsNilpotent a → b*a = 0 := by
  obtain ⟨b,hb,h⟩ := atKernel_annihilator M
  exact ⟨b,hb,fun a ha => h a ((reduced_at_iff M).mp inferInstance (mem_nilradical.mpr ha))⟩

end
end CharTwo.Local
