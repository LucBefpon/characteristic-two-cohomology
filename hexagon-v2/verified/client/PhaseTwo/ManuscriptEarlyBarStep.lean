import PhaseTwo.ManuscriptEarlyBarOperators

/-! # Induction on word length and the smaller of the two leading letters -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

def Good (m : ℕ) (j : Fin n) : Prop :=
  (∀ u ∈ space K n m, Square P (left P e) (e j) u) ∧
    ∀ i, j < i → ∀ u ∈ space K n m, Swap P (left P e) (e i) (e j) u

theorem earlier (j k : Fin n) (t : List (Fin n)) (hkt : (k::t).Pairwise (· < ·))
    (hjk : j < k) : (j::k::t).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_,hkt⟩
  intro i hi
  rcases List.mem_cons.mp hi with hi|hi
  · exact hi.symm ▸ hjk
  · exact hjk.trans ((List.pairwise_cons.mp hkt).1 _ hi)

theorem good_step (m : ℕ) (ih : ∀ r, r < m → ∀ j, Good P e r j)
    (j : Fin n) (lower : ∀ k, k < j → Good P e m k) : Good P e m j := by
  have prev (t : List (Fin n)) (ht : t.length < m) :
      (∀ x y, Swap P (left P e) x y (atom K t)) ∧
      Square P (left P e) (e j) (atom K t) ∧
      ∀ i, left P e (e i) (atom K t) ∈ space K n m := by
    refine ⟨swap_all _ e _ _ ?_,(ih _ ht j).1 _ (atom_mem _ le_rfl),?_⟩
    · exact fun a b hb => (ih _ ht b).2 a hb _ (atom_mem _ le_rfl)
    · exact fun i => space_mono ht (left_mem P e i t)
  have sq : ∀ u ∈ space K n m, Square P (left P e) (e j) u := by
    intro u hu
    refine space_induction (X := Square P (left P e) (e j)) ?_ ?_ ?_ ?_ hu
    · simp only [Square,map_zero]
    · intro a b ha hb
      unfold Square at ha hb ⊢
      rw [map_add,map_add,map_add,ha,hb]
    · intro c a ha
      unfold Square at ha ⊢
      rw [map_smul,map_smul,map_smul,ha]
    intro l hl
    by_cases h : l.Pairwise (· < ·)
    · cases l with
      | nil => exact square_ordered P e j [] (by simp)
      | cons k t =>
        by_cases hjk : j < k
        · exact square_ordered P e j _ (earlier j k t h hjk)
        obtain ⟨hs,hq,hv⟩ := prev t (by rw [List.length_cons] at hl; omega)
        rw [← prepend P e k t h]
        rcases (not_lt.mp hjk).eq_or_lt with eq|lt
        · subst k; exact square_overlap_self _ _ hs _ hq
        · exact square_overlap _ _ hs _ _ hq ((lower k lt).2 j lt _ (hv j))
    · unfold Square
      rw [left_unsorted _ _ _ h,left_unsorted _ _ _ h,map_zero]
  refine ⟨sq,?_⟩
  intro i hi u hu
  refine space_induction (X := Swap P (left P e) (e i) (e j)) ?_ ?_ ?_ ?_ hu
  · simp only [Swap,map_zero,add_zero]
  · intro a b ha hb
    unfold Swap at ha hb ⊢
    simp only [map_add,ha,hb]
    abel
  · intro c a ha
    unfold Swap at ha ⊢
    simp only [map_smul,ha,smul_add]
  intro l hl
  by_cases h : l.Pairwise (· < ·)
  · cases l with
    | nil => exact swap_ordered P e i j hi [] (by simp)
    | cons k t =>
      by_cases hjk : j < k
      · exact swap_ordered P e i j hi _ (earlier j k t h hjk)
      obtain ⟨hs,hq,hv⟩ := prev t (by rw [List.length_cons] at hl; omega)
      rw [← prepend P e k t h]
      rcases (not_lt.mp hjk).eq_or_lt with eq|lt
      · subst k; exact swap_overlap_self _ _ hs _ _ hq (sq _ (hv i))
      · exact swap_overlap _ _ hs _ _ _ ((lower k lt).2 i (lt.trans hi) _ (hv j))
          ((lower k lt).2 j lt _ (hv i))
  · unfold Swap
    rw [left_unsorted _ _ _ h,left_unsorted _ _ _ h,left_unsorted _ _ _ h,map_zero,map_zero,add_zero]

theorem good (m : ℕ) (j : Fin n) : Good P e m j := by
  induction m using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    induction j using (measure Fin.val).wf.induction with
    | h j lower => exact good_step P e m ih j lower

end
end PhaseTwo.Manuscript.Bar
