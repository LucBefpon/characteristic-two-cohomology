import SpinSplitEquations

/-!
# Matrix units from split Clifford relations

Each hyperbolic pair gives two square-zero operators whose anticommutator
is 1. In characteristic two operators at different sites commute. The
products below are ordered by the sites, in an arbitrary target algebra.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Mat (n : ℕ) (R : Type) := Matrix (Bits n) (Bits n) R
variable {n : ℕ} {A : Type} [Ring A]

structure Pairs (n : ℕ) (A : Type) [Ring A] where
  op : Fin n → Bool → A
  nil : ∀ i b, op i b * op i b = 0
  cross : ∀ i b, op i b * op i (!b) + op i (!b) * op i b = 1
  distant : ∀ i j, i ≠ j → ∀ b c, Commute (op i b) (op j c)

def flip (i : Fin n) (x : Bits n) : Bits n := fun j => if j = i then !(x i) else x j

@[simp] theorem flip_here (i : Fin n) (x : Bits n) : flip i x i = !(x i) := ite_eq_left rfl
theorem flip_away {i j : Fin n} (h : j ≠ i) (x : Bits n) : flip i x j = x j := ite_eq_right h

@[simp] theorem flip_flip (i : Fin n) (x : Bits n) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · rw [h,flip_here,flip_here,Bool.not_not]
  rw [flip_away h,flip_away h]

theorem flip_comm {i j : Fin n} (h : i ≠ j) (x : Bits n) :
    flip i (flip j x) = flip j (flip i x) := by
  funext k
  by_cases e : k = i
  · rw [e,flip_here,flip_away h,flip_away h,flip_here]
  by_cases f : k = j
  · rw [f,flip_away h.symm,flip_here,flip_here,flip_away h.symm]
  rw [flip_away e,flip_away f,flip_away f,flip_away e]

namespace Pairs
variable (a : Pairs n A)

def tail (a : Pairs (n+1) A) : Pairs n A where
  op i := a.op i.succ
  nil _ _ := a.nil _ _
  cross _ _ := a.cross _ _
  distant _ _ h := a.distant _ _ (fun e => h (Fin.succ_inj.mp e))

def cell (i : Fin n) (b c : Bool) :=
  if b = c then a.op i b * a.op i (!b) else a.op i b

theorem triple (i : Fin n) (b : Bool) :
    a.op i b * a.op i (!b) * a.op i b = a.op i b := by
  have h := congrArg (· * a.op i b) (a.cross i b)
  rwa [add_mul,mul_assoc (a.op i (!b)),a.nil,mul_zero,add_zero,one_mul] at h

theorem cell_mul (i : Fin n) (b c d e : Bool) :
    a.cell i b c * a.cell i d e = if c = d then a.cell i b e else 0 := by
  have h := a.triple i false
  have k := a.triple i true
  simp only [Bool.not_true,Bool.not_false] at h k
  cases b <;> cases c <;> cases d <;> cases e <;>
    simp only [cell,Bool.not_false,Bool.not_true,reduceCtorEq,ite_true,ite_false,
      ← mul_assoc,h,k,a.nil,zero_mul] <;>
    simp only [mul_assoc,a.nil,mul_zero,zero_mul]

theorem cell_sum (i : Fin n) : ∑ b, a.cell i b b = 1 := by
  simpa only [Fintype.sum_bool,cell,ite_true,Bool.not_true,Bool.not_false] using a.cross i true

theorem op_cell (i : Fin n) (b c : Bool) :
    a.op i b * a.cell i c c = if c = b then 0 else a.cell i (!c) c := by
  have h := a.triple i false
  have k := a.triple i true
  simp only [Bool.not_true,Bool.not_false] at h k
  cases b <;> cases c <;>
    simp only [cell,Bool.not_false,Bool.not_true,reduceCtorEq,ite_true,ite_false,
      ← mul_assoc,h,k,a.nil,zero_mul]

theorem cell_comm {z : A} {i : Fin n} (h : ∀ b, Commute z (a.op i b)) (b c : Bool) :
    Commute z (a.cell i b c) := by
  unfold cell
  split
  · exact (h _).mul_right (h _)
  exact h _

def word : {m : ℕ} → Pairs m A → Bits m → Bits m → A
  | 0, _, _, _ => 1
  | _+1, a, x, y => a.cell 0 (x 0) (y 0) * word a.tail (Fin.tail x) (Fin.tail y)

theorem word_comm {z : A} (h : ∀ i b, Commute z (a.op i b)) (x y : Bits n) :
    Commute z (a.word x y) := by
  induction n with
  | zero => exact Commute.one_right _
  | succ n ih =>
    rw [word]
    exact (a.cell_comm (h 0) _ _).mul_right (ih a.tail (fun i => h i.succ) _ _)

theorem move (a : Pairs (n+1) A) (x y : Bits n) (b c : Bool) :
    Commute (a.cell 0 b c) (a.tail.word x y) := by
  apply a.tail.word_comm
  intro i d
  exact (a.cell_comm (a.distant i.succ 0 (Fin.succ_ne_zero i) d) b c).symm

theorem word_mul (x y s t : Bits n) :
    a.word x y * a.word s t = if y = s then a.word x t else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_left (Subsingleton.elim y s),word,word,word,one_mul]
  | succ n ih =>
    have he : y = s ↔ y 0 = s 0 ∧ Fin.tail y = Fin.tail s := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      rintro ⟨h,k⟩
      exact funext (Fin.cases h fun i => congrFun k i)
    rw [word,word,word,mul_assoc,← mul_assoc (a.tail.word _ _),
      (a.move _ _ _ _).symm.eq,mul_assoc (a.cell 0 (s 0) (t 0)),← mul_assoc,
      cell_mul,ih]
    by_cases hy : y 0 = s 0 <;> by_cases hz : Fin.tail y = Fin.tail s <;> simp [he,hy,hz]

theorem word_sum : ∑ x : Bits n, a.word x x = 1 := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    change ∑ b, ∑ t : Bits n, a.word (Fin.cons b t) (Fin.cons b t) = 1
    simp only [word,Fin.cons_zero,Fin.tail_cons,← Finset.mul_sum,ih,mul_one,cell_sum]

theorem op_word (i : Fin n) (b : Bool) (x : Bits n) :
    a.op i b * a.word x x = if x i = b then 0 else a.word (flip i x) x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have he : Fin.tail (flip 0 x) = Fin.tail x := funext fun i =>
        flip_away (Fin.succ_ne_zero i) x
      rw [word,word,← mul_assoc,op_cell,flip_here,he]
      split <;> simp
    | succ i =>
      have he : Fin.tail (flip i.succ x) = flip i (Fin.tail x) := by
        funext j
        simp [Fin.tail,flip]
      rw [word,word,← mul_assoc,(a.cell_comm (a.distant i.succ 0 (Fin.succ_ne_zero i) b) _ _).eq,
        mul_assoc,show a.op i.succ b = a.tail.op i b from rfl,ih,flip_away (Fin.succ_ne_zero i).symm,he]
      change _ * (if x i.succ = b then _ else _) = _
      split <;> simp

end Pairs
end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
