import PhaseTwo.ManuscriptLatePfEdges

/-! # Corollary 12.2, extracting upper matrix entries and vector entries -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}

variable {i j : Letter n} {k : Fin n}

theorem coupled_alt (ha : idx i ≠ k) (hb : idx j ≠ k) :
    Alternating (edge R i (e k) + edge R j (f k)) := by
  have h₁ : i ≠ e k := fun h => ha (by rw [h,idx_e])
  have h₂ : j ≠ f k := fun h => hb (by rw [h,idx_f])
  constructor
  · intro a b
    rw [Matrix.add_apply,Matrix.add_apply,(alt_edge h₁).symm,(alt_edge h₂).symm]
  intro a
  rw [Matrix.add_apply,(alt_edge h₁).diag,(alt_edge h₂).diag,add_zero]

theorem coupled_first [CharP R 2] (ha : idx i ≠ k) (hb : idx j ≠ k) :
    scalar (edge R i (e k) + edge R j (f k)) 1 = 0 := by
  rw [first (coupled_alt ha hb)]
  refine sum_eq_zero fun a _ => ?_
  have h : idx (e a) = idx (f a) := by rw [idx_e,idx_f]
  rw [Matrix.add_apply,edge_cross (by rw [idx_e]; exact ha) h,
    edge_cross (by rw [idx_f]; exact hb) h,zero_add]

theorem coupled_square (ha : idx i ≠ k) (hb : idx j ≠ k) :
    (edge R i (e k) + edge R j (f k)) * sympJ R n * (edge R i (e k) + edge R j (f k)) =
      edge R i j + sympJ R n i j • edge R (e k) (f k) := by
  have he : idx (e k) = k := idx_e _
  have hf : idx (f k) = k := idx_f _
  rw [add_mul,add_mul,mul_add,mul_add,edge_square (by rwa [he]),edge_square (by rwa [hf]),
    zero_add,add_zero]
  ext a b
  rw [Matrix.add_apply,mul_edge,mul_edge,edge_mul,edge_mul,edge_mul,edge_mul,
    j_diff (show idx (e k) ≠ idx j by rwa [he,ne_comm]),
    j_diff (show idx i ≠ idx (f k) by rwa [hf]),
    j_diff (show idx (f k) ≠ idx i by rwa [hf,ne_comm]),
    j_diff (show idx j ≠ idx (e k) by rwa [he]),j_symmetric j i,e_entry,f_entry]
  simp only [ite_true,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,edge,Matrix.of_apply]
  ring

theorem coupled_vector (ha : idx i ≠ k) (a : Letter n) :
    (edge R i (e k) * sympJ R n).mulVec (fun b => δ R b (f k)) a = δ R a i := by
  have he (P : Mat n R) : P.mulVec (fun b => δ R b (f k)) a = P a (f k) := by
    simp [Matrix.mulVec,dotProduct,δ,mul_ite]
  rw [he,edge_mul,e_entry,ite_eq_left rfl,j_diff (by rwa [idx_f]),mul_zero,add_zero,mul_one]

theorem third_pair (hn : 3 ≤ n) (a b : Fin n) : ∃ c : Fin n, a ≠ c ∧ b ≠ c := by
  have hc : (Finset.univ : Finset (Fin n)).card > ({a,b} : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (card_le_two) hn
  obtain ⟨c,_,h⟩ := exists_mem_notMem_of_card_lt_card hc
  simp at h
  exact ⟨c,Ne.symm h.1,Ne.symm h.2⟩

theorem select_pair (hn : 3 ≤ n) (a : Fin n) (hij : i < j)
    (h : ¬(i = e a ∧ j = f a)) :
    ∃ k, idx i ≠ k ∧ idx j ≠ k ∧ (idx i = idx j → k = a) := by
  by_cases he : idx i = idx j
  · obtain ⟨hi,hj⟩ := same_pair hij he
    have hn : idx i ≠ a := by rintro rfl; exact h ⟨hi,hj⟩
    exact ⟨a,hn,he ▸ hn,fun _ => rfl⟩
  obtain ⟨k,hk,hl⟩ := third_pair hn (idx i) (idx j)
  exact ⟨k,hk,hl,fun e => False.elim (he e)⟩

end
end PhaseTwo.ManuscriptLate.Pf
