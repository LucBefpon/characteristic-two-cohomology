import PhaseTwo.ManuscriptLatePfLead

/-! # Proposition 12.1, infinitesimal invariants of the ordinary symmetric scheme -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable (K) [CharP K 2]

theorem invariant_sum (g : Minors.Tableau n r → K) (s : Finset (Minors.Tableau n r))
    (h : (∑ t ∈ s, g t • Minors.productAt (ordinary K n r) t) ∈ Fixed K (ordinary K n r)) :
    (∑ t ∈ s, g t • Minors.productAt (ordinary K n r) t) ∈ (principalMap K n r false).range := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty]; exact zero_mem _
    obtain ⟨x,hx,hm⟩ := exists_min_image s (fun t => height t.val) hs
    have hi : g x • Minors.productAt (ordinary K n r) x ∈ (principalMap K n r false).range := by
      by_cases hz : g x = 0
      · rw [hz,zero_smul]; exact zero_mem _
      apply (principalMap K n r false).range.toSubmodule.smul_mem
      refine paired_image K x fun a j => entry_even K h a j (j := height x.val) ?_
      rw [first_coeff K g s hx hm]
      exact hz
    rw [← add_sum_erase _ _ hx] at h ⊢
    refine add_mem hi (ih _ (erase_ssubset hx) ?_)
    simpa only [add_sub_cancel_left] using
      (Fixed K (ordinary K n r)).sub_mem h (principal_fixed n r false hi)

theorem principal_range (n r : ℕ) :
    (principalMap K n r false).range = Fixed K (ordinary K n r) := by
  refine le_antisymm (principal_fixed n r false) ?_
  let := ordinary_domain K n r
  let := charP_of_injective_algebraMap (algebraMap K (Minors.RankRing K n r)).injective 2
  intro y hy
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Minors.rankIdeal K n r) y
  have hs := Minors.polynomial_span (Minors.proj K n r) (r := r)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha) x
  obtain ⟨g,hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  change Minors.proj K n r x ∈ _ at hy ⊢
  rw [← hg] at hy ⊢
  exact invariant_sum K g g.support hy

theorem invariant_presentation (n r : ℕ) :
    RingHom.ker (principalMap K n r false).toRingHom = rankIdeal K n r false ∧
      (principalMap K n r false).range = Fixed K (ordinary K n r) :=
  ⟨principal_kernel K n r false,principal_range K n r⟩

end
end PhaseTwo.ManuscriptLate.Pf
