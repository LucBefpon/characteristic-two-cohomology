import PhaseTwo.ManuscriptEarlySpecialTorus
import PhaseTwo.ManuscriptEarlySpecialChamber

/-! # Maximality of the chosen torus -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

variable (K) (n : ℕ)

theorem diagonal_value (d : I n → K) (hd : ∏ i, d i = 1) :
    ∃ t : TorusPoints K n, ∀ i, (value t i).val = d i := by
  have hn : ∀ i, d i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp
    (hd.trans_ne one_ne_zero) i (Finset.mem_univ _)
  let t : TorusPoints K n := fun j => Units.mk0 _ (hn j.castSucc)
  refine ⟨t,fun i => ?_⟩
  cases i using Fin.lastCases with
  | cast i => rw [value_cast];rfl
  | last =>
    rw [value_last]
    let u := Units.mk0 _ (hn (Fin.last n))
    have he : (∏ j, t j) * u = 1 := by
      apply Units.ext
      rw [Units.val_mul,Units.val_one,Units.coe_prod]
      rw [Fin.prod_univ_castSucc] at hd
      exact hd
    rw [inv_eq_of_mul_eq_one_right he]
    rfl

theorem diagonal_mem (g : (group K n).Point K)
    (h : ∀ i j, i ≠ j → points K n K g i j = 0) :
    g ∈ (torus K n).τ.range := by
  let d := fun i => points K n K g i i
  have hd : (points K n K g).val = Matrix.diagonal d := by
    ext i j
    rw [Matrix.diagonal_apply]
    split
    · subst j;rfl
    · exact h _ _ ‹_›
  obtain ⟨t,ht⟩ := diagonal_value K n d (by
    rw [← Matrix.det_diagonal,← hd,determinant])
  refine ⟨t,(points K n K).injective ?_⟩
  rw [torus_matrix]
  apply Subtype.ext
  change Matrix.diagonal (fun i => (value t i).val) = _
  rw [hd,funext ht]

theorem maximal [Infinite K] : (torus K n).Maximal := by
  intro l S h
  apply le_antisymm _ h
  rintro _ ⟨u,rfl⟩
  apply diagonal_mem
  intro i j hij
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) (show letter i ≠ letter j from fun h => hij (letter_injective h))
  obtain ⟨v,hv⟩ := h (show (torus K n).τ t ∈ (torus K n).τ.range from ⟨_,rfl⟩)
  have hc : (torus K n).τ t * S.τ u = S.τ u * (torus K n).τ t := by
    rw [← hv,← map_mul,← map_mul,mul_comm]
  have hm := congrArg (fun g => points K n K g i j) hc
  simp only [map_mul,torus_matrix,Matrix.SpecialLinearGroup.coe_mul] at hm
  change (Matrix.diagonal (fun k => (value t k).val) * (points K n K (S.τ u)).val) i j =
    ((points K n K (S.τ u)).val * Matrix.diagonal (fun k => (value t k).val)) i j at hm
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm _ (value t j).val] at hm
  by_contra hx
  exact ht (by rw [character_letter,character_letter];exact Units.ext (mul_right_cancel₀ hx hm))

end
end PhaseTwo.Manuscript.Special
