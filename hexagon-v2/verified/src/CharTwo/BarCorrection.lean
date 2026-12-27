import CharTwo.BarCritical

/-!
# A primitive on one step of the PBW filtration

For an upper tuple with its first ascent cut, prescribe the value of the
primitive on the tuple with that cut removed. All other values are zero.
The primitive has zero polynomial diagonal. Subtracting its differential
clears the upper tuple without disturbing earlier words. Closedness
then clears the matched lower tuple.
-/

namespace CharTwo.Bar.PBW
noncomputable section
open Block

variable {K V ι : Type} [Field K] [NonUnitalRing V] [Module K V]
    [LinearOrder ι] [Fintype ι] (v : ι → V) (P : Presentation K v)

omit [Fintype ι] in
theorem Presentation.basis_eq : ⇑P.basis = word v := funext P.on_basis

def correctValue (k : ℕ) (f : Cochain K V) (w : List (Block ι)) :=
  if rank w = k then
    match expand w with
    | none => 0
    | some t => read v f t
  else 0

def correction (n k : ℕ) (f : Cochain K V) : Cochain K V :=
  realize P.basis n (correctValue v k f)

theorem correction_mem (n k : ℕ) (f : Cochain K V) :
    correction v P n k f ∈ piece K V n := realize_mem _ _ _

theorem read_correction (n k : ℕ) (f : Cochain K V) (w : List (Block ι)) :
    read v (correction v P n k f) w = if w.length = n then correctValue v k f w else 0 := by
  by_cases h : w.length = n
  · rw [ite_eq_left h, read, correction, ← Presentation.basis_eq v P, realize_eval _ _ _ _ h]
  · rw [ite_eq_right h]
    exact mem_piece.mp (correction_mem v P n k f) _ (by simpa using h)

theorem correction_earlier (n k : ℕ) (f : Cochain K V)
    (w : List (Block ι)) (hw : rank w < k) :
    read v (correction v P n k f) w = 0 := by
  rw [read_correction]
  simp [correctValue, ne_of_lt hw]

theorem correction_upper (n k : ℕ) (f : Cochain K V)
    (w : List (Block ι)) (hw : Upper w) : read v (correction v P n k f) w = 0 := by
  rw [read_correction]
  simp [correctValue, hw.expand_eq]

theorem correction_diagonal (n k : ℕ) (f : Cochain K V) :
    diagonal v (correction v P n k f) = 0 := by
  apply diagonal_zero_of_labels v (correction_mem v P n k f)
  intro p _
  rw [← read_singles, read_correction]
  simp [correctValue, expand_singles]

theorem correction_join (n k : ℕ) (f : Cochain K V) (hf : f ∈ piece K V (n + 1))
    (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι))
    (hd : (p ++ [x]).Pairwise (· ≥ ·)) (h : x < b.first)
    (hr : rank (cut p x b s) = k) :
    read v (correction v P n k f) (joinAt p x b s h) = read v f (cut p x b s) := by
  have hj : rank (joinAt p x b s h) = k := by simpa [rank] using hr
  rw [read_correction, correctValue, ite_eq_left hj, expand_joinAt p x b s hd h]
  split
  · rfl
  · symm
    exact mem_piece.mp hf _ (by rw [List.length_map, length_cut p x b s h]; omega)

variable [IsScalarTower K V V] [SMulCommClass K V V]

theorem d_correction_upper (n k : ℕ) (f : Cochain K V) (hf : f ∈ piece K V (n + 1))
    (w : List (Block ι)) (hr : rank w = k) (hw : Upper w) :
    read v (d K V (correction v P n k f)) w = read v f w := by
  obtain ⟨p, x, b, s, hd, h, rfl⟩ := hw
  rw [d_cut v P.toRelations _ p x b s hd h _ _, correction_join v P n k f hf p x b s hd h hr]
  · rw [hr]
    exact correction_earlier v P n k f
  · exact fun w _ hw => correction_upper v P n k f w hw

/-- Any closed cochain in the diagonal kernel, zero at earlier words
and on the upper tuples, vanishes on the entire current layer. -/
theorem layer_zero (R : Relations K v) {n k : ℕ} (f : Cochain K V) (hf : f ∈ piece K V n)
    (hc : d K V f = 0) (he : diagonal v f = 0)
    (hl : ∀ w, rank w < k → read v f w = 0)
    (hu : ∀ w, rank w = k → Upper w → read v f w = 0)
    (w : List (Block ι)) (hw : rank w = k) : read v f w = 0 := by
  rcases partition w with ⟨l, hd, rfl⟩ | ⟨p, x, b, s, h, hd, hpair⟩
  · exact critical_zero v l hd f hf he (by rw [hw]; exact hl)
  rcases hpair with rfl | rfl
  · exact hu _ hw ⟨p, x, b, s, hd, h, rfl⟩
  · have hr : rank (cut p x b s) = k := by simpa [rank] using hw
    rw [← d_cut v R _ p x b s hd h (by rw [hr]; exact hl) (by rw [hr]; exact hu), hc]
    rfl

omit [Fintype ι] [IsScalarTower K V V] [SMulCommClass K V V] in
@[simp] theorem read_sub (f g : Cochain K V) (w : List (Block ι)) :
    read v (f - g) w = read v f w - read v g w := rfl

/-- One step of eliminating the diagonal kernel. -/
theorem clear_layer [CharP K 2]
    (hchain : ∀ g : Cochain K V, diagonal v g = 0 → diagonal v (d K V g) = 0)
    (n k : ℕ) (f : Cochain K V) (hf : f ∈ piece K V (n+1))
    (hc : d K V f = 0) (he : diagonal v f = 0)
    (hl : ∀ w, rank w < k → read v f w = 0) :
    ∀ w, rank w < k + 1 → read v (f - d K V (correction v P n k f)) w = 0 := by
  have hl' : ∀ w, rank w < k → read v (f - d K V (correction v P n k f)) w = 0 := by
    intro w hw
    rw [read_sub, hl w hw, d_vanish_before v P.toRelations _ k
      (correction_earlier v P n k f) w hw, sub_zero]
  intro w hw
  rcases Nat.lt_succ_iff.mp hw |>.eq_or_lt with heq | hlt
  · apply layer_zero v P.toRelations _ ((piece K V (n+1)).sub_mem hf
      (d_mem_piece (correction_mem v P n k f))) _ _ hl' _ w heq
    · rw [map_sub, hc, d_sq, sub_zero]
    · rw [map_sub, he, hchain _ (correction_diagonal v P n k f), sub_zero]
    · intro t ht hu
      rw [read_sub, d_correction_upper v P n k f hf t ht hu, sub_self]
  · exact hl' w hlt

end
end CharTwo.Bar.PBW
