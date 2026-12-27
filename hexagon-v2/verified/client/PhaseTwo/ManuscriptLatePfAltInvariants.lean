import PhaseTwo.ManuscriptLatePfAltPaired

/-! # Proposition 12.1, infinitesimal invariants on the reduced alternating locus -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Y : Rect n R} {I H : Col n}
attribute [local instance] alt_domain alt_char
variable (K) [CharP K 2]

open MvPolynomial

theorem alt_first_coeff (K : Type) [Field K] [CharP K 2]
    (g : Tableau n r true → K) (s : Finset (Tableau n r true))
    {x : Tableau n r true} (hx : x ∈ s)
    (hmin : ∀ t ∈ s, height (double x).val ≤ height (double t).val) :
    ((altFrame K n r (∑ t ∈ s, g t • productAt (alternating K n r) 0 t)).coeff
      (height (double x).val)).coeff (signature (double x).val) = g x := by
  classical
  let u : Tableau n r true → Coordinates n K := fun y =>
    if height (double y).val = height (double x).val then g y • monomial (signature (double y).val) 1 else 0
  have hh (y) (hy : y ∈ s) :
      Initial (g y • Minors.productAt (witness K n r) (double y)) (height (double x).val) (u y) := by
    have ht := (tableau_initial K (double y)).smul (g y)
    by_cases he : height (double y).val = height (double x).val
    · rw [show u y = _ from ite_eq_left he,← he]
      exact ht
    rw [show u y = 0 from ite_eq_right he]
    exact ht.lower (lt_of_le_of_ne (hmin y hy) (Ne.symm he))
  have hs := init_coeff (Initial.sum hh)
  simp only [map_sum,map_smul,altFrame_product]
  rw [hs,coeff_sum,sum_eq_single_of_mem x hx]
  · have hu : u x = g x • monomial (signature (double x).val) 1 := ite_eq_left rfl
    rw [hu,coeff_smul,coeff_monomial,ite_eq_left rfl,smul_eq_mul,mul_one]
  intro y _ hy
  have hne : signature (double y).val ≠ signature (double x).val := fun h => hy (double_injective (signature_injective h))
  unfold u
  split
  · simp [coeff_monomial,hne]
  simp


theorem alt_invariant_sum (g : Tableau n r true → K) (s : Finset (Tableau n r true))
    (h : (∑ t ∈ s, g t • productAt (alternating K n r) 0 t) ∈ Fixed K (alternating K n r)) :
    (∑ t ∈ s, g t • productAt (alternating K n r) 0 t) ∈ (altMapP K n r).range := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty]; exact zero_mem _
    obtain ⟨x,hx,hm⟩ := exists_min_image s (fun t => height (double t).val) hs
    have hi : g x • productAt (alternating K n r) 0 x ∈ (altMapP K n r).range := by
      by_cases hz : g x = 0
      · rw [hz,zero_smul]; exact zero_mem _
      apply (altMapP K n r).range.toSubmodule.smul_mem
      obtain ⟨he,hd⟩ := alt_exponents h ((alt_first_coeff K g s hx hm).trans_ne hz)
      exact recognized_value K x he hd
    rw [← add_sum_erase _ _ hx] at h ⊢
    refine add_mem hi (ih _ (erase_ssubset hx) ?_)
    simpa only [add_sub_cancel_left] using
      (Fixed K (alternating K n r)).sub_mem h (altMapP_fixed K n r hi)

theorem altMapP_range (n r : ℕ) :
    (altMapP K n r).range = Fixed K (alternating K n r) := by
  refine le_antisymm (altMapP_fixed K n r) ?_
  intro y hy
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (rankIdeal K n r true) y
  have hs := polynomial_span (proj K n r true) (r := r) (alt := true)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha) x
  rw [alt_v] at hs
  obtain ⟨g,hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  change proj K n r true x ∈ _ at hy ⊢
  rw [← hg] at hy ⊢
  exact alt_invariant_sum K g g.support hy

theorem alternating_presentation (n r : ℕ) :
    Function.Surjective (altMap K n r) ∧
    RingHom.ker (altMap K n r).toRingHom = (rawAlternating K n r).radical ∧
    RingHom.ker (altMapP K n r).toRingHom = rankIdeal K n r true ∧
    (altMapP K n r).range = Fixed K (alternating K n r) :=
  ⟨altMap_surjective K n r,altMap_kernel K n r,altMapP_kernel K n r,altMapP_range K n r⟩

end
end PhaseTwo.ManuscriptLate.Pf
