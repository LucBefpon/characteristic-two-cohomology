import CharTwo.ValuativeTransfer

/-! # A uniform bound for membership along powers of an integral element -/
namespace CharTwo
open Polynomial
noncomputable section
set_option autoImplicit false

theorem integral_recurrence {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {x : S} (h : IsIntegral R x) :
    ∃ m : ℕ, ∀ D : Submodule R S, (∀ i < m, x^i ∈ D) → ∀ i : ℕ, x^i ∈ D := by
  obtain ⟨p,hp,he⟩ := h
  change aeval x p = 0 at he
  rw [aeval_eq_sum_range,Finset.sum_range_succ,hp.coeff_natDegree,one_smul] at he
  refine ⟨p.natDegree,fun D hd i => ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i p.natDegree with hi|hi
    · exact hd i hi
    have hz := congrArg (· * x^(i-p.natDegree)) he
    rw [add_mul,← pow_add,Nat.add_sub_of_le hi,zero_mul] at hz
    rw [eq_neg_of_add_eq_zero_right hz,
      Finset.sum_mul]
    apply D.neg_mem
    apply D.sum_mem
    intro j hj
    rw [smul_mul_assoc,← pow_add]
    exact D.smul_mem _ (ih _ (by have := Finset.mem_range.mp hj; omega))

end
end CharTwo
