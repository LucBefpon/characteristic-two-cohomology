import CharTwo.BarAugmentation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! Ordered monomials in the augmentation ideal, indexed by nonempty
subsets or equivalently by strictly increasing nonempty lists. -/
namespace CharTwo.Bar
noncomputable section
variable {ι V : Type*} [LinearOrder ι]

def Block (ι : Type*) [LinearOrder ι] :=
  {l : List ι // l ≠ [] ∧ l.Pairwise (· < ·)}

namespace Block

def letters (a : Block ι) : List ι := a.val

@[ext] theorem ext {a b : Block ι} (h : a.letters = b.letters) : a = b := Subtype.ext h

theorem ne_nil (a : Block ι) : a.letters ≠ [] := a.property.1

theorem sorted (a : Block ι) : a.letters.Pairwise (· < ·) := a.property.2

def single (i : ι) : Block ι := ⟨[i], by simp⟩

@[simp] theorem letters_single (i : ι) : (single i).letters = [i] := rfl

@[simp] theorem single_inj {i j : ι} : single i = single j ↔ i = j :=
  ⟨fun h => List.cons.inj (congrArg letters h) |>.1, fun h => congrArg single h⟩

def equivFinset (ι : Type*) [LinearOrder ι] : Block ι ≃ {s : Finset ι // s.Nonempty} where
  toFun a := ⟨a.letters.toFinset, (List.toFinset_nonempty_iff _).mpr a.ne_nil⟩
  invFun s := ⟨s.val.sort (· ≤ ·), by
    rw [← List.toFinset_nonempty_iff, Finset.sort_toFinset]
    exact s.property, s.val.sortedLT_sort.pairwise⟩
  left_inv a := Subtype.ext ((List.toFinset_sort (· ≤ ·) a.sorted.nodup).mpr
    (a.sorted.imp (fun h => le_of_lt h)))
  right_inv s := Subtype.ext (Finset.sort_toFinset s.val (· ≤ ·))

instance [Fintype ι] : Fintype (Block ι) := Fintype.ofEquiv _ (equivFinset ι).symm

instance : DecidableEq (Block ι) :=
  fun a b => decidable_of_iff (a.letters = b.letters) ⟨ext, congrArg letters⟩

@[simp] theorem equivFinset_apply (a : Block ι) :
    (equivFinset ι a).val = a.letters.toFinset := rfl

@[simp] theorem equivFinset_symm_letters (s : {s : Finset ι // s.Nonempty}) :
    ((equivFinset ι).symm s).letters = s.val.sort (· ≤ ·) := rfl

end Block

variable [NonUnitalRing V]

/-- Ordered nonempty products, with zero assigned to the unused empty list. -/
def mulList (v : ι → V) : List ι → V
  | [] => 0
  | [i] => v i
  | i :: j :: l => v i * mulList v (j :: l)

omit [LinearOrder ι] in
@[simp] theorem mulList_single (v : ι → V) (i : ι) : mulList v [i] = v i := by rw [mulList]

omit [LinearOrder ι] in
theorem mulList_cons (v : ι → V) (i : ι) (l : List ι) (hl : l ≠ []) :
    mulList v (i :: l) = v i * mulList v l := by
  cases l with
  | nil => contradiction
  | cons => rw [mulList]

omit [LinearOrder ι] in
theorem mulList_append (v : ι → V) (l r : List ι) (hl : l ≠ []) (hr : r ≠ []) :
    mulList v (l ++ r) = mulList v l * mulList v r := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [List.cons_append, mulList_cons v i _ (by simp [hr])]
    by_cases h : l = []
    · subst l
      simp
    · rw [ih h, mulList_cons v i l h, mul_assoc]

def word (v : ι → V) (a : Block ι) : V := mulList v a.letters

@[simp] theorem word_single (v : ι → V) (i : ι) : word v (Block.single i) = v i :=
  mulList_single v i

theorem word_mul (v : ι → V) (a b : Block ι) :
    word v a * word v b = mulList v (a.letters ++ b.letters) :=
  (mulList_append v _ _ a.ne_nil b.ne_nil).symm

theorem word_augmentationIdeal {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {ε : A →ₐ[K] K} (v : ι → augmentationIdeal ε) (a : Block ι) :
    (word v a).val = (a.letters.map fun i => (v i).val).prod := by
  unfold word
  generalize h : a.letters = l
  have hl : l ≠ [] := h ▸ a.ne_nil
  clear h
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases h : l = []
    · subst l
      simp
    · rw [mulList_cons v i l h, List.map_cons, List.prod_cons, ← ih h]
      rfl

end
end CharTwo.Bar
