import PhaseTwo.ManuscriptEarlyBarWords

/-! # The word-length filtration and the left multiplication operators -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

omit [CharP K 2] in
theorem map_space {m k : ℕ} (f : Ops K n)
    (hf : ∀ l : List (Fin n), l.length ≤ m → f (atom K l) ∈ space K n k)
    {x : Words K n} (hx : x ∈ space K n m) : f x ∈ space K n k := by
  exact (show space K n m ≤ (space K n k).comap f from
    Submodule.span_le.mpr (by rintro _ ⟨l,hl,rfl⟩; exact hf l hl)) hx

omit [CharP K 2] in
theorem trim {m : ℕ} (f : List (Fin n) → Words K n) {x : Words K n} (hx : x ∈ space K n m) :
    Finsupp.linearCombination K (fun l => if _hl : l.length ≤ m then f l else 0) x =
      Finsupp.linearCombination K f x := by
  refine space_induction (X := fun z =>
    Finsupp.linearCombination K (fun l => if _hl : l.length ≤ m then f l else 0) z =
      Finsupp.linearCombination K f z) ?_ ?_ ?_ ?_ hx
  · rw [map_zero,map_zero]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  · intro c a ha
    rw [map_smul,map_smul,ha]
  · intro l hl
    rw [comb_atom,comb_atom,dite_eq_left hl]

theorem raw_mem (i : Fin n) (l : List (Fin n)) :
    raw P e i l ∈ space K n (l.length + 1) := by
  rw [raw.eq_def]
  split
  · cases l with
    | nil => exact atom_mem _ le_rfl
    | cons j t =>
      dsimp only
      split
      · exact atom_mem _ le_rfl
      split
      · exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (space_mono (Nat.le_succ _) (raw_mem k t))
      · apply Submodule.add_mem
        · refine map_space _ ?_ (raw_mem i t)
          intro u hu
          rw [comb_atom,List.length_cons,dite_eq_left hu]
          exact space_mono (Nat.succ_le_succ hu) (raw_mem j u)
        · exact Submodule.sum_mem _ fun k _ =>
            Submodule.smul_mem _ _ (space_mono (Nat.le_succ _) (raw_mem k t))
  · exact Submodule.zero_mem _
termination_by cost i l
decreasing_by
  all_goals first | exact smaller_tail _ _ _ _ | exact smaller_left (by assumption) (by omega)

end
end PhaseTwo.Manuscript.Bar
