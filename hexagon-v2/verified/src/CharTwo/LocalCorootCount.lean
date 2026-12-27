import CharTwo.LocalToralBasis

/-!
# The three possibilities in the highest-coroot calculation

The integer dot product of the highest coroot coefficients and the
highest root pairings is two. This determines the linear dependence
of their active coordinates in characteristic two.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {I K : Type} [Fintype I] [Field K] [CharP K 2] {c m : I → ℤ}

structure PairTotal (c m : I → ℤ) : Prop where
  nonneg : ∀ i, 0 ≤ m i
  positive : ∀ i, m i ≠ 0 → 0 < c i
  total : ∑ i, c i * m i = 2

namespace PairTotal
variable (h : PairTotal c m)
include h

theorem nonnegative (i : I) : 0 ≤ c i * m i := by
  by_cases hi : m i = 0
  · rw [hi,mul_zero]
  exact mul_nonneg (h.positive i hi).le (h.nonneg i)

theorem zero_iff (i : I) : c i * m i = 0 ↔ m i = 0 := by
  rw [mul_eq_zero]
  exact or_iff_right_of_imp fun he => by
    by_contra hn
    exact (h.positive i hn).ne' he

theorem active (i : I) (hi : m i ≠ 0) :
    (c i = 1 ∧ m i = 2) ∨ (c i = 2 ∧ m i = 1) ∨ (c i = 1 ∧ m i = 1) := by
  have hc := h.positive i hi
  have hm := h.nonneg i
  have he := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => h.nonnegative j) (Finset.mem_univ i)
  rw [h.total] at he
  have hx := mul_le_mul_of_nonneg_left (show 1 ≤ m i by omega) hc.le
  have hy := mul_le_mul_of_nonneg_right (show 1 ≤ c i by omega) hm
  rw [mul_one] at hx
  rw [one_mul] at hy
  have hz : ¬(c i = 2 ∧ m i = 2) := by
    rintro ⟨h₁,h₂⟩
    rw [h₁,h₂] at he
    contradiction
  omega

theorem cases :
    (∃ i, ((c i = 1 ∧ m i = 2) ∨ (c i = 2 ∧ m i = 1)) ∧ ∀ j, j ≠ i → m j = 0) ∨
    (∃ i j, j ≠ i ∧ c i = 1 ∧ m i = 1 ∧ c j = 1 ∧ m j = 1 ∧
      ∀ k, k ≠ i → k ≠ j → m k = 0) := by
  classical
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.total.trans_ne (by decide))
  have hs := h.total
  rw [← Finset.add_sum_erase _ _ hi] at hs
  by_cases he : c i * m i = 2
  · refine Or.inl ⟨i,?_,fun j hj => (h.zero_iff j).mp ?_⟩
    · rcases h.active i ((h.zero_iff _).not.mp hn) with h₁|h₂|⟨h₁,h₂⟩
      · exact Or.inl h₁
      · exact Or.inr h₂
      rw [h₁,h₂] at he
      contradiction
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h.nonnegative k)).mp
        (show ∑ k ∈ Finset.univ.erase i, c k * m k = 0 by omega)
        j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  have h₁ : c i = 1 ∧ m i = 1 := by
    rcases h.active i ((h.zero_iff _).not.mp hn) with ⟨hc,hm⟩|⟨hc,hm⟩|h₁
    · exact (he (by rw [hc,hm,one_mul])).elim
    · exact (he (by rw [hc,hm,mul_one])).elim
    exact h₁
  rw [h₁.1,h₁.2,one_mul] at hs
  have hs' : ∑ j ∈ Finset.univ.erase i, c j * m j = 1 := by omega
  obtain ⟨j,hj,hn'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs'.trans_ne one_ne_zero)
  rw [← Finset.add_sum_erase _ _ hj] at hs'
  have hn'' := Finset.sum_nonneg (s := (Finset.univ.erase i).erase j) (fun k _ => h.nonnegative k)
  have hj' := h.nonnegative j
  have h₂ : c j = 1 ∧ m j = 1 := by
    rcases h.active j ((h.zero_iff _).not.mp hn') with ⟨hc,hm⟩|⟨hc,hm⟩|h₂
    · rw [hc,hm,one_mul] at hs'
      omega
    · rw [hc,hm,mul_one] at hs'
      omega
    exact h₂
  refine Or.inr ⟨i,j,(Finset.mem_erase.mp hj).1,h₁.1,h₁.2,h₂.1,h₂.2,?_⟩
  intro k hk hk'
  exact (h.zero_iff k).mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => h.nonnegative b)).mp (show ∑ b ∈ (Finset.univ.erase i).erase j,
      c b * m b = 0 by omega) k (Finset.mem_erase.mpr
        ⟨hk',Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩⟩))

theorem parallel (x : I → K) (hx : ∑ i, x i * (m i : K) = 0) :
    ∃ t : K, ∀ i, m i ≠ 0 → x i = t * (c i : K) := by
  classical
  rcases h.cases with ⟨i,hi,hj⟩ | ⟨i,j,hji,hc,hm,hc',hm',hk⟩
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hn =>
      by rw [hj j hn,Int.cast_zero,mul_zero])] at hx
    refine ⟨x i,fun j hn => ?_⟩
    obtain rfl := of_not_not (mt (hj j) hn)
    rcases hi with h₁|h₂
    · rw [h₁.1,Int.cast_one,mul_one]
    rw [h₂.2,Int.cast_one,mul_one] at hx
    rw [hx,zero_mul]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)
        (fun k h₀ hn => by rw [hk k (Finset.mem_erase.mp h₀).1 hn,Int.cast_zero,mul_zero]),
      hm,hm',Int.cast_one,mul_one,mul_one] at hx
    refine ⟨x i,fun k hn => ?_⟩
    by_cases hi : k = i
    · rw [hi,hc,Int.cast_one,mul_one]
    have hj := of_not_not (mt (hk k hi) hn)
    rw [hj,hc',Int.cast_one,mul_one]
    exact add_left_cancel (hx.trans (twice K (x i)).symm)

omit [CharP K 2] in
theorem zero_pairings (h₀ : ∀ i, (m i : K) = 0) :
    ∃ i, m i = 2 ∧ c i = 1 ∧ ∀ j, j ≠ i → m j = 0 := by
  rcases h.cases with ⟨i,hi,hj⟩ | ⟨i,_,_,_,hi,_⟩
  · rcases hi with ⟨h₁,h₂⟩ | ⟨_,h₂⟩
    · exact ⟨i,h₂,h₁,hj⟩
    exact (one_ne_zero (by rw [← Int.cast_one (R := K),← h₂,h₀])).elim
  exact (one_ne_zero (by rw [← Int.cast_one (R := K),← hi,h₀])).elim

end PairTotal
end
end CharTwo.Local
