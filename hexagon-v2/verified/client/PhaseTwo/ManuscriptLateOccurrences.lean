import PhaseTwo.ManuscriptLateLabels

/-! # Proposition 12.1, recovering all row multiplicities -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}
variable {w v : Word n} {t j : ℕ}

theorem occurs_sum (I : Col n) (j t : ℕ) :
    (∑ a ∈ front (2*n) t, occurs I a j) = if j < (below I t).card then 1 else 0 := by
  by_cases hj : j < (below I t).card
  · have hj' := hj.trans_le (card_le_card (show below I t ⊆ I from filter_subset _ _))
    obtain ⟨a,ha,hp⟩ := mem_image.mp (show j ∈ I.image (position I) by
      rw [positions,mem_range]; exact hj')
    have hfront : a ∈ front (2*n) t := mem_front.mpr ((position_before ha t).mp (by rwa [hp]))
    rw [sum_eq_single_of_mem a hfront,occurs,ite_eq_left ⟨ha,hp⟩,ite_eq_left hj]
    intro b _ hb
    exact ite_eq_right fun h => hb (position_inj I h.1 ha (h.2.trans hp.symm))
  rw [ite_eq_right hj]
  exact sum_eq_zero fun a ha => ite_eq_right fun h : a ∈ I ∧ position I a = j =>
    hj (h.2 ▸ (position_before h.1 t).mpr (mem_front.mp ha))

theorem below_all (I : Col n) : below I (2*n) = I := by
  ext i
  simp [below]

def countAt (l : List (Col n)) (a : Letter n) (j : ℕ) :=
  total l fun I => occurs I a j

def countBelow (l : List (Col n)) (t j : ℕ) :=
  total l fun I => if j < (below I t).card then 1 else 0

theorem totals (l : List (Col n)) (t j : ℕ) :
    (∑ a ∈ front (2*n) t, countAt l a j) = countBelow l t j := by
  induction l with
  | nil => simp [countAt,countBelow,total]
  | cons I l ih =>
    simp only [countAt,countBelow,total,List.map_cons,List.sum_cons,sum_add_distrib,occurs_sum] at *
    rw [ih]

theorem occurrences (hw : Legal w) (hv : Legal v) (he : signature w = signature v)
    (a : Letter n) (j : ℕ) :
    countAt (columns w) a j = countAt (columns v) a j := by
  have hh (b : Letter n) (hb : b.val ≠ 2*j) :
      countAt (columns w) b j = countAt (columns v) b j := by
    rw [countAt,countAt,signature_entry w b j hb,signature_entry v b j hb,he]
  by_cases ha : a.val = 2*j
  case neg => exact hh a ha
  have hs : countBelow (columns w) (2*n) j = countBelow (columns v) (2*n) j := by
    simp only [countBelow,below_all,signature_diag hw,signature_diag hv,he]
  have hm : a ∈ front (2*n) (2*n) := mem_front.mpr a.isLt
  rw [← totals,← totals,← sum_erase_add _ _ hm,← sum_erase_add _ (fun b =>
    countAt (columns v) b j) hm] at hs
  have he' : (∑ b ∈ (front (2*n) (2*n)).erase a, countAt (columns w) b j) =
      ∑ b ∈ (front (2*n) (2*n)).erase a, countAt (columns v) b j :=
    sum_congr rfl fun b hb => hh b (fun h => (mem_erase.mp hb).1 (Fin.ext (h.trans ha.symm)))
  exact add_left_cancel (he' ▸ hs)

theorem thresholds (hw : Legal w) (hv : Legal v) (he : signature w = signature v)
    (t j : ℕ) : countBelow (columns w) t j = countBelow (columns v) t j := by
  rw [← totals,← totals]
  exact sum_congr rfl fun _ _ => occurrences hw hv he _ _

end
end PhaseTwo.ManuscriptLate.Minors
