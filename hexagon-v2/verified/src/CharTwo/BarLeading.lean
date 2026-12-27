import CharTwo.BarAdjacent
import CharTwo.BarMatching
import CharTwo.BarStraighten

/-!
# The differential at a matched cut

For each fixed flattened word, straightening kills disordered merges
modulo earlier words. On a matched upper tuple, every later ordered merge
retains the first ascent cut. Consequently the value of the differential
there is precisely the value on the matched lower tuple whenever earlier
words and upper tuples at that index vanish.
-/

namespace CharTwo.Bar.PBW
noncomputable section
open Block
variable {K V ι : Type} [Field K] [NonUnitalRing V] [Module K V] [LinearOrder ι]
  (v : ι → V)

def read (f : Cochain K V) (w : List (Block ι)) := f (w.map (word v))

@[simp] theorem single_values (p : List ι) :
    (p.map single).map (word v) = p.map v := by
  induction p <;> simp [*]

@[simp] theorem word_comp_single : word v ∘ single = v := funext (word_single v)

@[simp] theorem read_singles (f : Cochain K V) (p : List ι) :
    read v f (p.map single) = f (p.map v) := by simp [read]

@[simp] theorem word_cons (x : ι) (b : Block ι) (h : x < b.first) :
    word v (cons x b h) = v x * word v b := by
  rw [word, letters_cons, mulList_cons v x _ b.ne_nil]
  rfl

theorem cut_eq (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι)) :
    cut p x b s = (p ++ [x]).map single ++ b :: s := by simp [cut]

theorem flat_merge (p : List (Block ι)) {a b c : Block ι} (s : List (Block ι))
    (hc : c.letters = a.letters ++ b.letters) :
    flat (p ++ c :: s) = flat (p ++ a :: b :: s) := by simp [hc]

private theorem upper_tail_merge (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι))
    (hd : (p ++ [x]).Pairwise (· ≥ ·)) (h : x < b.first)
    (t : List (Block ι)) (a c m : Block ι) (r : List (Block ι))
    (he : b :: s = t ++ a :: c :: r) (hm : m.letters = a.letters ++ c.letters) :
    Upper (((p ++ [x]).map single ++ t) ++ m :: r) := by
  cases t with
  | nil =>
    have hb : b = a := (List.cons.inj he).1
    subst a
    have hh : m.first = b.first := by
      unfold first
      rw [List.head_eq_getElem, List.head_eq_getElem]
      simp [hm, List.getElem_append_left, List.length_pos_of_ne_nil b.ne_nil]
    refine ⟨p, x, m, r, hd, by rwa [hh], ?_⟩
    rw [List.append_nil, cut_eq]
  | cons z t =>
    have hb : b = z := (List.cons.inj he).1
    subst z
    exact ⟨p, x, b, t ++ m :: r, hd, h, by rw [cut_eq, List.append_assoc]; rfl⟩

private theorem descending_no_merge (a b : ι) (ha : a ≥ b) (c : Block ι)
    (hc : c.letters = (single a).letters ++ (single b).letters) : False := by
  have hs := c.sorted
  simp [hc] at hs
  exact (not_lt_of_ge ha) hs

variable [Fintype ι]

def rank (w : List (Block ι)) := index (flat w)

theorem rank_merge (p : List (Block ι)) {a b c : Block ι} (s : List (Block ι))
    (hc : c.letters = a.letters ++ b.letters) :
    rank (p ++ c :: s) = rank (p ++ a :: b :: s) := congrArg index (flat_merge p s hc)

variable [IsScalarTower K V V] [SMulCommClass K V V]

/-- To kill an internal product it suffices to kill the leading ordered
merge (if any) and every word of strictly lower rank. -/
theorem merge_zero (R : Relations K v) (f : Cochain K V)
    (p : List (Block ι)) (a b : Block ι) (s : List (Block ι))
    (hl : ∀ w, rank w < rank (p ++ a :: b :: s) → read v f w = 0)
    (hc : ∀ c : Block ι, c.letters = a.letters ++ b.letters → read v f (p ++ c :: s) = 0) :
    f (p.map (word v) ++ word v a * word v b :: s.map (word v)) = 0 := by
  rw [word_mul]
  by_cases hs : (a.letters ++ b.letters).Pairwise (· < ·)
  · let c : Block ι := ⟨a.letters ++ b.letters, by simp [a.ne_nil], hs⟩
    have he := hc c rfl
    rw [read, List.map_append, List.map_cons] at he
    exact he
  · apply lower_product v R (slot f (p.map (word v)) (s.map (word v))) _ hs
    intro c h
    have he := hl (p ++ c :: s) (by
      simpa only [rank, flat_append, flat_cons, List.append_assoc] using
        index_context h (flat p) (flat s))
    rw [read, List.map_append, List.map_cons] at he
    exact he

/-- Triangularity of the differential for the flattened-word ordering. -/
theorem d_vanish_before (R : Relations K v) (f : Cochain K V) (k : ℕ)
    (h : ∀ w, rank w < k → read v f w = 0) (w : List (Block ι)) (hw : rank w < k) :
    read v (d K V f) w = 0 := by
  apply Raw.d_zero_of_merges (word v) f.val w
  intro p a b s he
  subst w
  exact merge_zero v R f p a b s (fun t ht => h t (ht.trans hw))
    (fun c hc => h _ (by rwa [rank_merge p s hc]))

private theorem d_cut_left (R : Relations K v) (f : Cochain K V)
    (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι))
    (hd : (p ++ [x]).Pairwise (· ≥ ·))
    (hl : ∀ w, rank w < rank (cut p x b s) → read v f w = 0) :
    Raw.d (fun l => f (l ++ word v b :: s.map (word v))) (p.map v ++ [v x]) = 0 := by
  rw [show p.map v ++ [v x] = (p ++ [x]).map v by simp]
  apply Raw.d_zero_of_merges v
  intro t i j r he
  have hij : i ≥ j := (List.pairwise_cons.mp (List.pairwise_append.mp (he ▸ hd)).2.1).1 j
    (by simp)
  have he' : cut p x b s = t.map single ++ single i :: single j :: (r.map single ++ b :: s) :=
    by rw [cut_eq, he]; simp
  rw [he'] at hl
  have hz := merge_zero v R f (t.map single) (single i) (single j)
    (r.map single ++ b :: s) hl (fun c hc => (descending_no_merge i j hij c hc).elim)
  simpa using hz

private theorem d_cut_right (R : Relations K v) (f : Cochain K V)
    (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι))
    (hd : (p ++ [x]).Pairwise (· ≥ ·)) (h : x < b.first)
    (hl : ∀ w, rank w < rank (cut p x b s) → read v f w = 0)
    (hu : ∀ w, rank w = rank (cut p x b s) → Upper w → read v f w = 0) :
    Raw.d (fun l => f ((p.map v ++ [v x]) ++ l)) (word v b :: s.map (word v)) = 0 := by
  apply Raw.d_zero_of_merges (word v) _ (b :: s)
  intro t a c r he
  have he' : cut p x b s = ((p ++ [x]).map single ++ t) ++ a :: c :: r := by
    rw [cut_eq, he, List.append_assoc]
  rw [he'] at hl hu
  have hz := merge_zero v R f ((p ++ [x]).map single ++ t) a c r hl (fun m hm =>
    hu _ (rank_merge _ r hm) (upper_tail_merge p x b s hd h t a c m r he hm))
  simpa using hz

/-- The paired coefficient has unit pivot. -/
theorem d_cut (R : Relations K v) (f : Cochain K V)
    (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι))
    (hd : (p ++ [x]).Pairwise (· ≥ ·)) (h : x < b.first)
    (hl : ∀ w, rank w < rank (cut p x b s) → read v f w = 0)
    (hu : ∀ w, rank w = rank (cut p x b s) → Upper w → read v f w = 0) :
    read v (d K V f) (cut p x b s) = read v f (joinAt p x b s h) := by
  simp only [read, cut, joinAt, List.map_append, single_values, List.map_cons,
    word_single, word_cons, d_apply]
  rw [Raw.d_at_cut, d_cut_left v R f p x b s hd hl, d_cut_right v R f p x b s hd h hl hu,
    zero_add, add_zero]

end
end CharTwo.Bar.PBW
