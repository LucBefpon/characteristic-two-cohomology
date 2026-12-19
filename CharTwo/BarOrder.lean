import CharTwo.BarBlock
import Mathlib.Data.List.Lex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Max

/-!
# A finite ordering for the ordered monomial argument

The key of a word compares length before lexicographic order. Thus
straightening an inverted pair, or replacing a pair by one letter,
strictly lowers the key, even inside a longer word. Finiteness of the
alphabet gives each word a natural number index.
-/
namespace CharTwo.Bar
noncomputable section

/-- All words of length at most `n` in a finite alphabet. -/
def shortWords (α : Type) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ.biUnion fun i : α => (shortWords α n).image (i :: ·))

@[simp] theorem mem_shortWords {α : Type} [Fintype α] [DecidableEq α] {l : List α} {n : ℕ} :
    l ∈ shortWords α n ↔ l.length ≤ n := by
  induction n generalizing l with
  | zero => simp [shortWords]
  | succ n ih =>
    cases l <;> simp [shortWords, ih]

namespace PBW
variable {ι : Type} [LinearOrder ι]

def key (l : List ι) : ℕ ×ₗ List ι := toLex (l.length, l)

theorem key_lt {a b : List ι} :
    key a < key b ↔ a.length < b.length ∨ a.length = b.length ∧ a < b :=
  Prod.Lex.toLex_lt_toLex

private theorem lex_suffix {a b : List ι} (h : a < b) (hlen : a.length = b.length)
    (r : List ι) : a ++ r < b ++ r := by
  rw [← List.lex_lt] at h ⊢
  induction h with
  | nil => simp at hlen
  | rel h => exact List.Lex.rel h
  | cons _ ih => exact List.Lex.cons (ih (by simpa using hlen))

theorem key_context {a b : List ι} (h : key a < key b) (l r : List ι) :
    key (l ++ (a ++ r)) < key (l ++ (b ++ r)) := by
  rw [key_lt] at h ⊢
  rcases h with h | ⟨hl, ht⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨by simp [hl], List.lex_lt.mp
      (List.Lex.append_left _ (List.lex_lt.mpr (lex_suffix ht hl r)) l)⟩

variable [Fintype ι]

def below (l : List ι) := (shortWords ι l.length).filter fun a => key a < key l

@[simp] theorem mem_below {a b : List ι} : a ∈ below b ↔ key a < key b := by
  rw [below, Finset.mem_filter, mem_shortWords]
  exact and_iff_right_of_imp fun h => (key_lt.mp h).elim le_of_lt (fun t => t.1.le)

def index (l : List ι) := (below l).card

theorem index_strict {a b : List ι} (h : key a < key b) : index a < index b := by
  have hs : below a ⊆ below b := fun _ hx => mem_below.mpr (lt_trans (mem_below.mp hx) h)
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
    ⟨a, mem_below.mpr h, fun ha => (lt_irrefl _) (mem_below.mp ha)⟩)

theorem index_context {a b : List ι} (h : index a < index b) (l r : List ι) :
    index (l ++ (a ++ r)) < index (l ++ (b ++ r)) := by
  apply index_strict
  apply key_context
  rcases lt_trichotomy (key a) (key b) with hab | hab | hab
  · exact hab
  · have he : a = b := congrArg (fun x : ℕ ×ₗ List ι => (ofLex x).2) hab
    exact (ne_of_lt h (congrArg index he)).elim
  · exact (not_lt_of_ge (index_strict hab).le h).elim

theorem index_cons {a b : List ι} (h : index a < index b) (x : ι) :
    index (x :: a) < index (x :: b) := by
  simpa using index_context h [x] []

theorem index_swap {x y : ι} (h : x < y) :
    index [x,y] < index [y,x] :=
  index_strict (key_lt.mpr (Or.inr ⟨rfl, List.lex_lt.mp (List.Lex.rel h)⟩))

theorem index_shorten (x y z : ι) : index [z] < index [x,y] :=
  index_strict (key_lt.mpr (Or.inl (by simp)))

theorem index_smaller_head {x y : ι} {a b : List ι} (h : x < y) (hl : a.length = b.length) :
    index (x :: a) < index (y :: b) :=
  index_strict (key_lt.mpr (Or.inr ⟨by simp [hl], List.lex_lt.mp (List.Lex.rel h)⟩))

end PBW
end
end CharTwo.Bar
