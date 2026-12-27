import PhaseTwo.ManuscriptLatePfEven

/-! # Proposition 12.1, recognizing doubled columns by the parity of the exponents -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {w : Word n} {L : Text n} {I H : Col n}

def Paired (L : Text n) := ∀ t j, 2 ∣ countBelow L t j

theorem paired_first (ho : (I::H::L).Pairwise Before) (h : Paired (I::H::L)) : I = H := by
  have he (t : ℕ) : (below I t).card = (below H t).card := by
    have hi := ((List.pairwise_cons.mp ho).1 H List.mem_cons_self).2 t
    by_contra hn
    have hl : (below H t).card < (below I t).card := lt_of_le_of_ne hi (Ne.symm hn)
    have hz : countBelow (H::L) t (below H t).card = 0 := by
      have hh := count_pos (List.pairwise_cons.mp ho).2 t (below H t).card
      omega
    have hp := h t (below H t).card
    rw [count_cons,ite_eq_left hl,hz] at hp
    omega
  ext a
  rw [mem_by_counts,mem_by_counts,he,he]

theorem paired_tail (h : Paired (I::I::L)) : Paired L := by
  intro t j
  have hp := h t j
  rw [count_cons,count_cons] at hp
  split at hp <;> omega

theorem paired_of_even (hl : Legal w)
    (he : ∀ a j, Even (signature w (.inl (a,j)))) : Paired (columns w) := by
  have hn (j : ℕ) (a : Letter n) (ha : a.val ≠ 2*j) :
      2 ∣ countAt (columns w) a j := by
    rw [countAt,signature_entry _ _ _ ha]
    exact even_iff_two_dvd.mp (he _ _)
  have hh (a : Letter n) (j : ℕ) : 2 ∣ countAt (columns w) a j := by
    by_cases ha : a.val = 2*j
    case neg => exact hn _ _ ha
    have hx : 2 ∣ countBelow (columns w) (2*n) j := by
      simp only [countBelow,below_all,signature_diag hl]
      exact dvd_mul_right _ _
    have hm : a ∈ front (2*n) (2*n) := mem_front.mpr a.isLt
    rw [← totals,← sum_erase_add _ _ hm] at hx
    have hy : 2 ∣ ∑ b ∈ (front (2*n) (2*n)).erase a, countAt (columns w) b j :=
      dvd_sum fun b hb => hn j b (fun h => (mem_erase.mp hb).1 (Fin.ext (h.trans ha.symm)))
    exact (Nat.dvd_add_right hy).mp hx
  intro t j
  rw [← totals]
  exact dvd_sum fun a _ => hh a j

theorem paired_word (ho : (columns w).Pairwise Before) (h : Paired (columns w)) :
    ∃ L : Text n, duplicate L = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons x w ih =>
    obtain ⟨I,H⟩ := x
    change (I :: H :: columns w).Pairwise Before at ho
    have he := paired_first ho h
    subst H
    obtain ⟨L,hL⟩ := ih (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).2 (paired_tail h)
    exact ⟨I::L,congrArg (List.cons (I,I)) hL⟩

theorem paired_image (K : Type) [Field K] [CharP K 2] (x : Minors.Tableau n r)
    (he : ∀ a j, Even (signature x.val (.inl (a,j)))) :
    Minors.productAt (ordinary K n r) x ∈ (principalMap K n r false).range := by
  obtain ⟨L,hL⟩ := paired_word x.property.ordered (paired_of_even x.property.legal he)
  let := ordinary_domain K n r
  let := charP_of_injective_algebraMap (algebraMap K (Minors.RankRing K n r)).injective 2
  refine ⟨valAt (spGenP K n) (spGenV K n) L,?_⟩
  have hp := (ordinary_facts K n r).1
  have hh := val_map (generic K n) (spGenV K n) (principalMap K n r false).toRingHom L
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,principalMap,eval_p (point_alt hp),eval_v] at hh
  refine hh.trans ?_
  rw [word_entry hp false L (by simp),hL]
  rfl

end
end PhaseTwo.ManuscriptLate.Pf
