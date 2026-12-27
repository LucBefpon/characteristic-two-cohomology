import PhaseTwo.ManuscriptLateOccurrences
import PhaseTwo.ManuscriptLateStraightening

/-! # Proposition 12.1, row multiplicities determine a standard tableau

For every row and every initial segment of the alphabet, the columns
meeting both conditions form a prefix. A nonempty prefix contains
the first column. Recover this column and remove it.
-/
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

theorem mem_by_counts (a : Letter n) (I : Col n) :
    a ∈ I ↔ (below I a.val).card < (below I (a.val+1)).card := by
  constructor
  · intro ha
    exact (position_before ha _).mpr (Nat.lt_add_one _)
  intro h
  by_contra hn
  have hs : below I (a.val+1) ⊆ below I a.val := by
    intro b hb
    obtain ⟨hb,hlt⟩ := mem_filter.mp hb
    have he : b.val ≠ a.val := fun e => hn (Fin.ext e ▸ hb)
    exact mem_filter.mpr ⟨hb,by omega⟩
  exact h.not_ge (card_le_card hs)

theorem count_cons (I : Col n) (l : List (Col n)) (t j : ℕ) :
    countBelow (I::l) t j =
      (if j < (below I t).card then 1 else 0) + countBelow l t j := rfl

theorem count_zero (l : List (Col n)) (h : ∀ I ∈ l, (below I t).card ≤ j) :
    countBelow l t j = 0 := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    rw [count_cons,ite_eq_right (h I List.mem_cons_self).not_gt,zero_add]
    exact ih (fun H hH => h H (List.mem_cons_of_mem _ hH))

theorem count_pos {l : List (Col n)} (h : (I::l).Pairwise Before) (t j : ℕ) :
    0 < countBelow (I::l) t j ↔ j < (below I t).card := by
  rw [count_cons]
  by_cases hj : j < (below I t).card
  · rw [ite_eq_left hj]
    omega
  have hh : ∀ H ∈ l, (below H t).card ≤ j :=
    fun H hH => (((List.pairwise_cons.mp h).1 H hH).2 t).trans (le_of_not_gt hj)
  rw [ite_eq_right hj,count_zero l hh,add_zero]
  omega

theorem recover {l l' : List (Col n)}
    (hp : ∀ I ∈ l, 0 < I.card) (hp' : ∀ I ∈ l', 0 < I.card)
    (hl : l.Pairwise Before) (hl' : l'.Pairwise Before)
    (he : ∀ t j, countBelow l t j = countBelow l' t j) : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons I l' =>
      have hc := (count_pos hl' (2*n) 0).mpr (by rw [below_all]; exact hp' I List.mem_cons_self)
      rw [← he] at hc
      exact (Nat.lt_irrefl 0 hc).elim
  | cons I l ih =>
    cases l' with
    | nil =>
      have hc := (count_pos hl (2*n) 0).mpr (by rw [below_all]; exact hp I List.mem_cons_self)
      rw [he] at hc
      exact (Nat.lt_irrefl 0 hc).elim
    | cons J l' =>
      have hc (t : ℕ) : (below I t).card = (below J t).card := by
        have h (j) : j < (below I t).card ↔ j < (below J t).card := by
          rw [← count_pos hl,he,← count_pos hl']
        have := h (below I t).card
        have := h (below J t).card
        omega
      have hij : I = J := by
        ext a
        rw [mem_by_counts,mem_by_counts,hc,hc]
      subst J
      congr 1
      refine ih (fun H h => hp H (List.mem_cons_of_mem _ h))
        (fun H h => hp' H (List.mem_cons_of_mem _ h)) (List.pairwise_cons.mp hl).2
        (List.pairwise_cons.mp hl').2 ?_
      intro t j
      have hh := he t j
      rw [count_cons,count_cons] at hh
      exact add_left_cancel hh

theorem positive_columns (hw : Legal w) : ∀ I ∈ columns w, 0 < I.card := by
  intro I hI
  obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp hI
  obtain ⟨hp,hc⟩ := hw x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · exact hp
  exact hc ▸ hp

theorem columns_injective : Function.Injective (columns (n := n)) := by
  intro w v he
  induction w generalizing v with
  | nil => cases v <;> simp [columns] at *
  | cons x w ih =>
    cases v with
    | nil => simp [columns] at he
    | cons y v =>
      change x.1 :: x.2 :: columns w = y.1 :: y.2 :: columns v at he
      simp only [List.cons.injEq] at he
      exact congrArg₂ List.cons (Prod.ext he.1 he.2.1) (ih he.2.2)

theorem signature_injective {r : ℕ} {x y : Tableau n r} (he : signature x.val = signature y.val) :
    x = y := Subtype.ext (columns_injective (recover (positive_columns x.property.legal)
      (positive_columns y.property.legal) x.property.ordered y.property.ordered
      (thresholds x.property.legal y.property.legal he)))

end
end PhaseTwo.ManuscriptLate.Minors
