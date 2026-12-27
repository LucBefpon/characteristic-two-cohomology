import CharTwo.BarOrder

/-!
# Matching the leading terms of the bar differential

Read the letters of a tuple of increasing blocks from left to right.
At the first strict ascent, either there is a cut or both letters
belong to one block. Inserting or removing this cut pairs the two
tuples. The unpaired tuples are exactly the weakly decreasing words
of single letters.
-/

namespace CharTwo.Bar
noncomputable section
variable {ι : Type} [LinearOrder ι]

namespace Block

def first (a : Block ι) : ι := a.letters.head a.ne_nil

@[simp] theorem first_single (i : ι) : (single i).first = i := rfl

theorem letters_eq (a : Block ι) : a.letters = a.first :: a.letters.tail :=
  (List.cons_head_tail a.ne_nil).symm

theorem first_le (a : Block ι) {i : ι} (hi : i ∈ a.letters) : a.first ≤ i :=
  (a.sorted.imp (fun h => le_of_lt h)).rel_head hi

def cons (x : ι) (a : Block ι) (h : x < a.first) : Block ι :=
  ⟨x :: a.letters, List.cons_ne_nil _ _, List.pairwise_cons.mpr
    ⟨fun _ hi => lt_of_lt_of_le h (a.first_le hi), a.sorted⟩⟩

@[simp] theorem letters_cons (x : ι) (a : Block ι) (h : x < a.first) :
    (cons x a h).letters = x :: a.letters := rfl

@[simp] theorem first_cons (x : ι) (a : Block ι) (h : x < a.first) :
    (cons x a h).first = x := rfl

theorem cases_single_cons (a : Block ι) : (∃ i, a = single i) ∨
    ∃ (x : ι) (b : Block ι) (h : x < b.first), a = cons x b h := by
  by_cases h : a.letters.tail = []
  · exact Or.inl ⟨a.first, ext (by rw [a.letters_eq, h]; rfl)⟩
  · let b : Block ι := ⟨a.letters.tail, h, a.sorted.tail⟩
    have hl : a.first < b.first := a.sorted.rel_head_tail (List.head_mem h)
    exact Or.inr ⟨a.first, b, hl, ext a.letters_eq⟩

end Block

namespace PBW
open Block

def flat (w : List (Block ι)) : List ι := w.flatMap letters

@[simp] theorem flat_nil : flat (ι := ι) [] = [] := rfl
@[simp] theorem flat_cons (a : Block ι) (w : List (Block ι)) :
    flat (a :: w) = a.letters ++ flat w := rfl
@[simp] theorem flat_append (p q : List (Block ι)) :
    flat (p ++ q) = flat p ++ flat q := List.flatMap_append
@[simp] theorem flat_singles (p : List ι) : flat (p.map single) = p := by
  induction p <;> simp [*]

def cut (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι)) :=
  p.map single ++ single x :: b :: s

def joinAt (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι)) (h : x < b.first) :=
  p.map single ++ cons x b h :: s

@[simp] theorem flat_cut (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι)) :
    flat (cut p x b s) = p ++ x :: (b.letters ++ flat s) := by simp [cut]

@[simp] theorem flat_joinAt (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι))
    (h : x < b.first) : flat (joinAt p x b s h) = p ++ x :: (b.letters ++ flat s) := by
  simp [joinAt]

theorem length_cut (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι))
    (h : x < b.first) : (cut p x b s).length = (joinAt p x b s h).length + 1 := by
  simp [cut, joinAt, Nat.add_assoc]

/-- The first strict ascent is a cut. -/
def Upper (w : List (Block ι)) : Prop :=
  ∃ p x b s, (p ++ [x]).Pairwise (· ≥ ·) ∧ x < b.first ∧ w = cut p x b s

def rising (x : ι) : List (Block ι) → Bool
  | [] => false
  | b :: _ => decide (x < b.first)

/-- Insert the first ascent cut if it is absent, with `none` for
both upper and unpaired words. -/
def expand : List (Block ι) → Option (List (Block ι))
  | [] => none
  | a :: w =>
    if ht : a.letters.tail = [] then
      if rising a.first w then none else (expand w).map (a :: ·)
    else some (single a.first :: ⟨a.letters.tail, ht, a.sorted.tail⟩ :: w)

theorem expand_single (x : ι) (w : List (Block ι)) :
    expand (single x :: w) =
      if rising x w then none else (expand w).map (single x :: ·) := by
  rw [expand]
  by_cases h : rising x w = true <;> simp [h]

theorem expand_singles (p : List ι) : expand (p.map single) = none := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [expand_single, ih]

private theorem expand_skip (y : ι) (a : Block ι) (s : List (Block ι)) (h : a.first ≤ y) :
    expand (single y :: a :: s) = (expand (a :: s)).map (single y :: ·) := by
  simp [expand_single, rising, not_lt.mpr h]

theorem expand_cut (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι))
    (hd : (p ++ [x]).Pairwise (· ≥ ·)) (h : x < b.first) :
    expand (cut p x b s) = none := by
  induction p with
  | nil => simp [cut, expand_single, rising, h]
  | cons y p ih =>
    have ht := (List.pairwise_cons.mp hd).2
    specialize ih ht
    have hn := (List.pairwise_cons.mp hd).1
    cases p with
    | nil =>
      rw [show cut [y] x b s = single y :: single x :: b :: s from rfl,
        expand_skip y _ _ (by exact hn x (by simp)), show expand (single x :: b :: s) = none from ih]
      rfl
    | cons z p =>
      rw [show cut (y :: z :: p) x b s = single y :: single z :: cut p x b s from rfl,
        expand_skip y _ _ (by exact hn z (by simp)),
        show expand (single z :: cut p x b s) = none from ih]
      rfl

theorem expand_joinAt (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι))
    (hd : (p ++ [x]).Pairwise (· ≥ ·)) (h : x < b.first) :
    expand (joinAt p x b s h) = some (cut p x b s) := by
  induction p with
  | nil =>
    change expand (cons x b h :: s) = some (single x :: b :: s)
    rw [expand, dite_eq_right (show (cons x b h).letters.tail ≠ [] from b.ne_nil)]
    rfl
  | cons y p ih =>
    specialize ih (List.pairwise_cons.mp hd).2
    have hn := (List.pairwise_cons.mp hd).1
    cases p with
    | nil =>
      change expand (single y :: cons x b h :: s) = _
      rw [expand_skip y _ _ (by exact hn x (by simp)),
        show expand (cons x b h :: s) = some (cut [] x b s) from ih]
      rfl
    | cons z p =>
      change expand (single y :: single z :: joinAt p x b s h) = _
      rw [expand_skip y _ _ (by exact hn z (by simp)),
        show expand (single z :: joinAt p x b s h) = some (cut (z :: p) x b s) from ih]
      rfl

theorem Upper.expand_eq {w : List (Block ι)} (hw : Upper w) : expand w = none := by
  obtain ⟨p, x, b, s, hd, h, rfl⟩ := hw
  exact expand_cut p x b s hd h

private theorem descending_cons {a : Block ι} {w : List (Block ι)} {x : ι} (hx : a.first ≤ x)
    {l r : List ι} (he : flat (a :: w) = l ++ r) (hd : l.Pairwise (· ≥ ·)) :
    (x :: l).Pairwise (· ≥ ·) := by
  cases l with
  | nil => simp
  | cons y l =>
    rw [flat_cons, a.letters_eq, List.cons_append, List.cons_append] at he
    have hy : x ≥ y := (List.cons.inj he).1 ▸ hx
    rw [← List.isChain_iff_pairwise, List.isChain_cons_cons, List.isChain_iff_pairwise]
    exact ⟨hy, hd⟩

/-- Complete matching, including the unpaired cases. -/
theorem partition (w : List (Block ι)) :
    (∃ l : List ι, l.Pairwise (· ≥ ·) ∧ w = l.map single) ∨
    ∃ (p : List ι) (x : ι) (b : Block ι) (s : List (Block ι)) (h : x < b.first), (p ++ [x]).Pairwise (· ≥ ·) ∧
      (w = cut p x b s ∨ w = joinAt p x b s h) := by
  induction w with
  | nil => exact Or.inl ⟨[], by simp⟩
  | cons a w ih =>
    rcases a.cases_single_cons with ⟨x, rfl⟩ | ⟨x, b, h, rfl⟩
    · cases w with
      | nil => exact Or.inl ⟨[x], by simp⟩
      | cons a w =>
        by_cases h : x < a.first
        · exact Or.inr ⟨[], x, a, w, h, by simp, Or.inl rfl⟩
        have hx := le_of_not_gt h
        rcases ih with ⟨l, hd, he⟩ | ⟨p, y, b, s, hy, hd, he⟩
        · have hd' := descending_cons (w := w) hx (l := l) (r := []) (by rw [he]; simp) hd
          exact Or.inl ⟨x :: l, hd', by rw [he]; rfl⟩
        · have hd' := descending_cons (w := w) hx (l := p ++ [y]) (r := b.letters ++ flat s)
            (by rcases he with he | he <;> rw [he] <;> simp) hd
          refine Or.inr ⟨x :: p, y, b, s, hy, hd', ?_⟩
          exact he.imp (congrArg (single x :: ·)) (congrArg (single x :: ·))
    · exact Or.inr ⟨[], x, b, w, h, by simp, Or.inr rfl⟩

end PBW
end
end CharTwo.Bar
