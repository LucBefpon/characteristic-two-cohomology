import PhaseTwo.SeparablePointGroup

/-!
# Recover Laurent coefficients from a point and its powers

For each pair of distinct eigenvalues, raise both to a common Frobenius
power landing in the intermediate field. The shifted moment minus the
old moment times the second powered eigenvalue eliminates one term.
Induction recovers the remaining coefficients after division in the field.
-/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice PhaseTwo.SeparablePoint
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L I : Type} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) (h : Pure E L)

include h in
theorem large_power (x : L) :
    ∃ n : ℕ, ∀ m ≥ n, x ^ (2 ^ m) ∈ E := by
  obtain ⟨n,u,hu⟩ := h x
  refine ⟨n,fun m hm => ?_⟩
  rw [← Nat.add_sub_of_le hm,pow_add,pow_mul,← hu]
  exact pow_mem u.property (2^(m-n) : ℕ)

variable [CharP L 2]
include h in
theorem moments {s : Finset I} {α c : I → L}
    (hi : Set.InjOn α (↑s : Set I))
    (hm : ∀ n : ℕ, (∑ i ∈ s, c i * α i ^ n) ∈ E) :
    ∀ i ∈ s, c i ∈ E := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    have hsub : (↑s : Set I) ⊆ ↑(insert j s : Finset I) := Finset.subset_insert _ _
    have hs (i : I) (hi' : i ∈ s) : c i ∈ E := by
      obtain ⟨n,hn⟩ := large_power E h (α i)
      obtain ⟨m,hm'⟩ := large_power E h (α j)
      let N := 2 ^ (max n m)
      have h₁ : α i ^ N ∈ E := hn _ (le_max_left _ _)
      have h₂ : α j ^ N ∈ E := hm' _ (le_max_right _ _)
      have hne : α i ^ N - α j ^ N ≠ 0 := by
        intro he
        have hij := hi (hsub hi') (Finset.mem_insert_self _ _)
          (iterateFrobenius_inj L 2 (max n m) (sub_eq_zero.mp he))
        exact hj (hij ▸ hi')
      let d := fun k => c k * (α k ^ N - α j ^ N)
      have hd (l : ℕ) : (∑ k ∈ s, d k * α k ^ l) ∈ E := by
        have he : (∑ k ∈ s, d k * α k ^ l) =
            (∑ k ∈ insert j s, c k * α k ^ (l + N)) -
            (∑ k ∈ insert j s, c k * α k ^ l) * α j ^ N := by
          rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_insert hj,pow_add,
            ← mul_assoc,sub_self,zero_add]
          apply Finset.sum_congr rfl
          intro k _
          dsimp only [d]
          rw [pow_add]
          ring
        rw [he]
        exact E.sub_mem (hm _) (E.mul_mem (hm _) h₂)
      have hc := E.div_mem (ih (hi.mono hsub) hd i hi') (E.sub_mem h₁ h₂)
      dsimp only [d] at hc
      rwa [mul_div_cancel_right₀ _ hne] at hc
    intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl|hi'
    · have h₀ := hm 0
      simp only [pow_zero,mul_one,Finset.sum_insert hj] at h₀
      have he := E.sub_mem h₀ (E.sum_mem hs)
      rwa [add_sub_cancel_right] at he
    exact hs i hi'

end
end PhaseTwo.SplitField
