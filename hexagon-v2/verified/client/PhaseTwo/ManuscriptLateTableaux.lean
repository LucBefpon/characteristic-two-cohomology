import PhaseTwo.ManuscriptLateSymplecticRank
import PhaseTwo.ManuscriptLateCrossShuffle
import Mathlib.Data.List.Lex

/-! # Proposition 12.1, pairs of columns and the straightening order

The three comparisons, in order, are total paired-letter content,
a score increasing with a larger leading column, and the reversed
lexicographic order on a list recording lengths and letter sums.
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
abbrev Tile (n : ℕ) := Col n × Col n
abbrev Word (n : ℕ) := List (Tile n)

def below (I : Col n) (t : ℕ) := I.filter fun i => i.val < t
def cost (I : Col n) : ℕ := ∑ a ∈ I, a.val

def Before (I H : Col n) : Prop :=
  H.card ≤ I.card ∧ ∀ t, (below H t).card ≤ (below I t).card

theorem Before.trans {I H J : Col n} (h : Before I H) (h' : Before H J) : Before I J :=
  ⟨h'.1.trans h.1,fun t => (h'.2 t).trans (h.2 t)⟩

instance : Trans (Before (n := n)) Before Before := ⟨fun h h' => h.trans h'⟩

def Proper (x : Tile n) : Prop := 0 < x.1.card ∧ x.1.card = x.2.card

def Legal (w : Word n) : Prop := ∀ x ∈ w, Proper x

def columns (w : Word n) : List (Col n) := w.flatMap fun x => [x.1,x.2]

structure Standard (r : ℕ) (w : Word n) : Prop where
  legal : Legal w
  good : ∀ I ∈ columns w, Admissible I ∧ I.card ≤ r
  ordered : (columns w).Pairwise Before

def value (Z : Matrix (Letter n) (Letter n) R) (w : Word n) : R :=
  (w.map (fun x => minor Z x.1 x.2)).prod

def degree (w : Word n) : ℕ := (w.map fun x => x.1.card).sum
def content (w : Word n) : ℕ := (w.map fun x => mass x.1 + mass x.2).sum
def score (w : Word n) : ℕ := (w.map fun x => 3 ^ x.1.card).sum
def record (w : Word n) : List ℕ :=
  w.flatMap fun x => [2*n-x.1.card,cost x.1,cost x.2]
def quality (w : Word n) : ℕ ×ₗ ℕ ×ₗ (List ℕ)ᵒᵈ :=
  toLex (content w,toLex (score w,OrderDual.toDual (record w)))

variable (u v w : Word n)

@[simp] theorem legal_append : Legal (u ++ v) ↔ Legal u ∧ Legal v := by
  simp only [Legal,List.mem_append,or_imp,forall_and]

@[simp] theorem legal_cons {x : Tile n} : Legal (x::u) ↔ Proper x ∧ Legal u := by
  simp [Legal]

@[simp] theorem degree_append : degree (u ++ v) = degree u + degree v := by
  simp [degree]
@[simp] theorem content_append : content (u ++ v) = content u + content v := by
  simp [content]
@[simp] theorem score_append : score (u ++ v) = score u + score v := by
  simp [score]
@[simp] theorem record_append : record (u ++ v) = record u ++ record v := by
  simp [record]
@[simp] theorem value_append (Z : Matrix (Letter n) (Letter n) R) :
    value Z (u ++ v) = value Z u * value Z v := by simp [value]

theorem better_content (p q : Word n) (h : content u < content v) :
    quality (p ++ u ++ q) < quality (p ++ v ++ q) := by
  apply Prod.Lex.left
  simp only [content_append]
  omega

theorem better_score (p q : Word n) (h : content u = content v) (h' : score u < score v) :
    quality (p ++ u ++ q) < quality (p ++ v ++ q) := by
  simp only [quality,content_append,h,score_append]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

theorem better_record (p q : Word n) (h : content u = content v) (hs : score u = score v)
    (hr : ∀ l, record v ++ l < record u ++ l) :
    quality (p ++ u ++ q) < quality (p ++ v ++ q) := by
  simp only [quality,content_append,h,score_append,hs,record_append,List.append_assoc]
  exact Prod.Lex.right _ (Prod.Lex.right _ (List.Lex.append_left _ (hr _) _))

theorem Legal.bounded {w : Word n} (h : Legal w) : w.length ≤ degree w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons x w ih =>
    obtain ⟨⟨hx,_⟩,hw⟩ := (legal_cons _).mp h
    have := ih hw
    change _ ≤ x.1.card + degree w
    rw [List.length_cons]
    omega

def words (n : ℕ) : ℕ → Finset (Word n)
  | 0 => {[]}
  | d+1 => insert [] ((univ ×ˢ words n d).image fun p => p.1 :: p.2)

theorem mem_words (d : ℕ) (hw : w.length ≤ d) : w ∈ words n d := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => simp [words]
    | cons => simp at hw
  | succ d ih =>
    rw [words]
    cases w with
    | nil => exact mem_insert_self _ _
    | cons x w =>
      rw [List.length_cons] at hw
      exact mem_insert_of_mem (mem_image.mpr ⟨(x,w),mem_product.mpr
        ⟨mem_univ _,ih w (by omega)⟩,rfl⟩)

end
end PhaseTwo.ManuscriptLate.Minors
