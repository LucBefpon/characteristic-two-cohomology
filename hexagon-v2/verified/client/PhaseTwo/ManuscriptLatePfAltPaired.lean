import PhaseTwo.ManuscriptLatePfAltEven

/-! # Proposition 12.1, recognition of alternating invariant products

The missing pivot multiplicities are determined by the diagonal
parameters. The fourth-power condition on doubled columns then
forces the undoubled tableau to consist of equal consecutive pairs.
-/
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
variable {w : Word n} {L : Text n}

theorem quarters (hl : Legal w) (he : ∀ a j, 4 ∣ signature w (.inl (a,j)))
    (hd : ∀ j, 2 ∣ signature w (.inr j)) :
    ∀ t j, 4 ∣ countBelow (columns w) t j := by
  have hn (j : ℕ) (a : Letter n) (ha : a.val ≠ 2*j) :
      4 ∣ countAt (columns w) a j := by
    rw [countAt,signature_entry _ _ _ ha]
    exact he _ _
  have hh (a : Letter n) (j : ℕ) : 4 ∣ countAt (columns w) a j := by
    by_cases ha : a.val = 2*j
    case neg => exact hn _ _ ha
    have hx : 4 ∣ countBelow (columns w) (2*n) j := by
      simp only [countBelow,below_all,signature_diag hl]
      have := hd j
      omega
    have hm : a ∈ front (2*n) (2*n) := mem_front.mpr a.isLt
    rw [← totals,← sum_erase_add _ _ hm] at hx
    have hy : 4 ∣ ∑ b ∈ (front (2*n) (2*n)).erase a, countAt (columns w) b j :=
      dvd_sum fun b hb => hn j b (fun h => (mem_erase.mp hb).1 (Fin.ext (h.trans ha.symm)))
    exact (Nat.dvd_add_right hy).mp hx
  intro t j
  rw [← totals]
  exact dvd_sum fun a _ => hh a j

theorem twice_count (L : Text n) (t j : ℕ) :
    countBelow (columns (duplicate L)) t j = 2 * countBelow L t j := by
  induction L with
  | nil => rfl
  | cons I L ih =>
    change countBelow (I::I::columns (duplicate L)) t j = _
    rw [count_cons,count_cons,count_cons,ih]
    omega

theorem recognized (hl : Valid L) (ho : L.Pairwise Before) (h : Paired L) :
    ∃ M : Text n, columns (duplicate M) = L := by
  induction L using List.twoStepInduction with
  | nil => exact ⟨[],rfl⟩
  | singleton I =>
    have hp := h (2*n) 0
    rw [count_cons,below_all,ite_eq_left (hl _ List.mem_cons_self)] at hp
    exact (by decide : ¬ 2 ∣ 1) hp |>.elim
  | cons_cons I H L ih _ =>
    obtain rfl := paired_first ho h
    have hh := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).2
    obtain ⟨M,hM⟩ := ih (fun J hj => hl J (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
      hh (paired_tail h)
    refine ⟨I::M,?_⟩
    change I::I::columns (duplicate M) = _
    rw [hM]

theorem recognized_value (x : Tableau n r true)
    (he : ∀ a j, 4 ∣ signature (double x).val (.inl (a,j)))
    (hd : ∀ j, 2 ∣ signature (double x).val (.inr j)) :
    productAt (alternating K n r) 0 x ∈ (altMapP K n r).range := by
  have h : Paired x.val := by
    intro t j
    have hh := quarters (double x).property.legal he hd t j
    change 4 ∣ countBelow (columns (duplicate x.val)) t j at hh
    rw [twice_count] at hh
    omega
  obtain ⟨L,hL⟩ := recognized x.property.valid x.property.ordered h
  refine ⟨valAt (spGenP K n) (spGenV K n) L,?_⟩
  have hs : (alternating K n r).transpose = alternating K n r :=
    Matrix.ext fun i j => (alt_facts K n r).alt.symm j i
  have hh := val_map (generic K n) (spGenV K n) (altMapP K n r).toRingHom L
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,altMapP,eval_p (point_alt hs),eval_v] at hh
  rw [repeated_value (alt_facts K n r).alt,hL] at hh
  exact hh

end
end PhaseTwo.ManuscriptLate.Pf
