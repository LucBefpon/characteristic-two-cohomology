import CharTwo.LocalWeighted

/-!
# Homogeneous linear and quadratic polynomials over small fields

Even over the field of two elements, values on vectors determine a
homogeneous polynomial of degree at most two. Take a monomial with
minimal support and evaluate at the indicator of that support.
-/

namespace CharTwo.Local
noncomputable section
open MvPolynomial
variable {I K : Type} [Field K]

theorem exponent_one {a : I →₀ ℕ} (ha : Finsupp.degree a ≤ 2)
    (hs : 1 < a.support.card) (i : I) (hi : i ∈ a.support) : a i = 1 := by
  have hpos (j) (hj : j ∈ a.support) : 1 ≤ a j :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  by_contra h
  have hlt := Finset.sum_lt_sum hpos ⟨i,hi,lt_of_le_of_ne (hpos i hi) (Ne.symm h)⟩
  rw [← Finsupp.degree_apply, Finset.sum_const, smul_eq_mul, mul_one] at hlt
  omega

theorem exponent_unique {a b : I →₀ ℕ} (ha : Finsupp.degree a ≤ 2)
    (he : Finsupp.degree a = Finsupp.degree b) (hs : a.support = b.support) : a = b := by
  classical
  ext i
  by_cases h : i ∈ a.support
  · have hb := hs ▸ h
    by_cases hc : 1 < a.support.card
    · rw [exponent_one ha hc i h, exponent_one (he ▸ ha) (hs ▸ hc) i hb]
    have h₁ : a.support = {i} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      exact ⟨h,fun j hj => Finset.card_le_one.mp (le_of_not_gt hc) j hj i h⟩
    simpa only [Finsupp.degree_apply, ← hs, h₁, Finset.sum_singleton] using he
  · rw [Finsupp.notMem_support_iff.mp h, Finsupp.notMem_support_iff.mp (hs ▸ h)]

open Classical in
theorem indicator_monomial (s : Finset I) (a : I →₀ ℕ) (c : K) :
    aeval (fun i => if i ∈ s then (1 : K) else 0) (monomial a c) =
      if a.support ⊆ s then c else 0 := by
  rw [aeval_monomial, Algebra.algebraMap_self_apply, Finsupp.prod]
  split
  next h =>
    rw [Finset.prod_eq_one (fun i hi => by rw [ite_eq_left (h hi), one_pow]), mul_one]
  next h =>
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
    rw [Finset.prod_eq_zero hi (by
      rw [ite_eq_right hn, zero_pow (Finsupp.mem_support_iff.mp hi)]), mul_zero]

theorem small_degree_zero {n : ℕ} (hn : n ≤ 2) {p : Q I K} (hp : p.IsHomogeneous n)
    (h : ∀ y : I → K, aeval y p = 0) : p = 0 := by
  classical
  by_contra hne
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image p.support (fun a => a.support.card)
    (Finset.nonempty_iff_ne_empty.mpr (fun he => hne (by rw [p.as_sum, he, Finset.sum_empty])))
  have hdeg (b) (hb : b ∈ p.support) : Finsupp.degree b = n :=
    Int.natCast_inj.mp (Vertex.hom_nat.mpr hp (mem_support_iff.mp hb))
  let y := fun i => if i ∈ a.support then (1 : K) else 0
  have he := h y
  rw [p.as_sum] at he
  rw [map_sum, Finset.sum_eq_single_of_mem a ha, indicator_monomial,
    ite_eq_left (Finset.Subset.refl _)] at he
  · exact (mem_support_iff.mp ha) he
  · intro b hb hba
    rw [indicator_monomial, ite_eq_right]
    intro hsub
    exact hba (exponent_unique ((hdeg b hb).le.trans hn)
      ((hdeg b hb).trans (hdeg a ha).symm) (Finset.eq_of_subset_of_card_le hsub (hmin b hb)))

theorem small_degree_ext {n : ℕ} (hn : n ≤ 2) {p q : Q I K}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n)
    (h : ∀ y : I → K, aeval y p = aeval y q) : p = q :=
  sub_eq_zero.mp (small_degree_zero hn (hp.sub hq) fun y => by rw [map_sub, h, sub_self])

end
end CharTwo.Local
