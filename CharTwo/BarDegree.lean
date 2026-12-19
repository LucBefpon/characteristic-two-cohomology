import CharTwo.BarCochain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators

/-! Word length gives the cohomological grading. On homogeneous
cochains the multiplication formula really is concatenation. -/
namespace CharTwo.Bar
noncomputable section
open Cochain

variable (K V : Type*) [Field K] [NonUnitalRing V] [Module K V]

/-- Degree `n` normalized bar cochains. -/
def piece (n : ℕ) : Submodule K (Cochain K V) where
  carrier := {f | ∀ l : List V, l.length ≠ n → f l = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg l hl
    exact (Cochain.add_apply f g l).trans (by rw [hf l hl, hg l hl, zero_add])
  smul_mem' := by
    intro c f hf l hl
    exact (Cochain.smul_apply c f l).trans (by rw [hf l hl, smul_zero])

/-- Extract a single length from a finite sum of cochains. -/
def part (n : ℕ) : Cochain K V →ₗ[K] Cochain K V where
  toFun f := ⟨fun l => if l.length = n then f l else 0, by
    constructor
    · intro l r
      simp only [List.length_append, List.length_cons]
      by_cases h : l.length + (r.length + 1) = n
      · simp only [ite_eq_left h]
        exact f.multi l r
      · simp only [ite_eq_right h]
        exact ⟨fun _ _ => (zero_add _).symm, fun _ _ => (smul_zero _).symm⟩
    · exact ⟨n, fun l hl => ite_eq_right (ne_of_gt hl)⟩⟩
  map_add' f g := by
    ext l
    change (if l.length = n then f l + g l else 0) =
      (if l.length = n then f l else 0) + (if l.length = n then g l else 0)
    split <;> simp
  map_smul' c f := by
    ext l
    change (if l.length = n then c • f l else 0) = c • (if l.length = n then f l else 0)
    split <;> simp

variable {K V} {p q : ℕ} {f g : Cochain K V}

theorem mem_piece : f ∈ piece K V p ↔ ∀ l : List V, l.length ≠ p → f l = 0 := Iff.rfl

theorem part_apply (n : ℕ) (f : Cochain K V) (l : List V) :
    part K V n f l = if l.length = n then f l else 0 := rfl

theorem part_mem (n : ℕ) (f : Cochain K V) : part K V n f ∈ piece K V n :=
  fun _ hl => ite_eq_right hl

theorem part_same (hf : f ∈ piece K V p) : part K V p f = f := by
  ext l
  rw [part_apply]
  split
  · rfl
  · exact (mem_piece.mp hf _ ‹_›).symm

theorem part_other (hf : f ∈ piece K V p) (h : q ≠ p) : part K V q f = 0 := by
  ext l
  rw [part_apply, Cochain.zero_apply]
  split
  · exact mem_piece.mp hf _ (by omega)
  · rfl

theorem one_mem_piece : (1 : Cochain K V) ∈ piece K V 0 := by
  intro l h
  cases l <;> simp_all

theorem algebraMap_mem_piece (c : K) : algebraMap K (Cochain K V) c ∈ piece K V 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (piece K V 0).smul_mem c one_mem_piece

theorem of_mem_piece_zero (hf : f ∈ piece K V 0) :
    f = algebraMap K (Cochain K V) (f []) := by
  ext l
  cases l with
  | nil => simp [algebraMap_apply]
  | cons x l => rw [mem_piece.mp hf _ (by simp), algebraMap_apply, Raw.unit_cons, mul_zero]

theorem shift_mem (hf : f ∈ piece K V (p + 1)) (x : V) :
    shift x f ∈ piece K V p :=
  fun l hl => mem_piece.mp hf (x :: l) (by simpa using hl)

theorem shift_piece_zero (hf : f ∈ piece K V 0) (x : V) : shift x f = 0 := by
  ext l
  exact mem_piece.mp hf (x :: l) (by simp)

/-- Ordinary normalized cup product on a pair of consecutive blocks. -/
theorem cup_append (hf : f ∈ piece K V p) (g : Cochain K V) (l r : List V)
    (hl : l.length = p) : (f * g) (l ++ r) = f l * g r := by
  subst p
  induction l generalizing f with
  | nil =>
    rw [of_mem_piece_zero hf, ← Algebra.smul_def, algebraMap_apply, Raw.unit_nil, mul_one]
    rfl
  | cons x l ih =>
    rw [List.cons_append, mul_cons, mem_piece.mp hf [] (by simp), zero_mul, zero_add]
    exact ih (shift_mem hf x)

theorem mul_mem_piece (hf : f ∈ piece K V p) (hg : g ∈ piece K V q) :
    f * g ∈ piece K V (p + q) := by
  intro l hl
  induction l generalizing p f with
  | nil =>
    rw [mul_nil]
    by_cases hp : p = 0
    · rw [mem_piece.mp hg [] (by omega), mul_zero]
    · rw [mem_piece.mp hf [] (by simp [Ne.symm hp]), zero_mul]
  | cons x l ih =>
    rw [List.length_cons] at hl
    cases p with
    | zero =>
      rw [of_mem_piece_zero hf, ← Algebra.smul_def, Cochain.smul_apply,
        mem_piece.mp hg _ (by simp; omega), smul_zero]
    | succ p =>
      rw [mul_cons, mem_piece.mp hf [] (by simp), zero_mul, zero_add]
      exact ih (shift_mem hf x) (by omega)

theorem sum_apply {ι : Type*} (s : Finset ι) (a : ι → Cochain K V) (l : List V) :
    (∑ i ∈ s, a i) l = ∑ i ∈ s, a i l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Cochain.add_apply, ih]

theorem sum_parts_of_bound {N : ℕ} (hf : Raw.Bound f.val N) :
    ∑ i ∈ Finset.range (N + 1), part K V i f = f := by
  ext l
  rw [sum_apply]
  by_cases h : l.length ≤ N
  · rw [Finset.sum_eq_single_of_mem l.length (Finset.mem_range.mpr (by omega))]
    · rw [part_apply, ite_eq_left rfl]
    · intro i _ hi
      rw [part_apply, ite_eq_right (Ne.symm hi)]
  · have hz : f l = 0 := hf l (by omega)
    simp [part_apply, hz]

theorem sum_parts (f : Cochain K V) :
    ∃ N, ∑ i ∈ Finset.range N, part K V i f = f := by
  obtain ⟨n, hn⟩ := f.bounded
  exact ⟨n + 1, sum_parts_of_bound hn⟩

variable [IsScalarTower K V V] [SMulCommClass K V V]

/-- The bar differential on a word only sees values on words one
letter shorter. -/
theorem d_congr (l : List V) (h : ∀ r : List V, r.length + 1 = l.length → f r = g r) :
    d K V f l = d K V g l := by
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [d_cons, d_cons, ih (f := shift x f) (g := shift x g)]
    · cases l with
      | nil => rfl
      | cons y l => exact congrArg _ (h (x * y :: l) rfl)
    · intro r hr
      exact h (x :: r) (by simp [hr])

theorem d_mem_piece (hf : f ∈ piece K V p) : d K V f ∈ piece K V (p + 1) := by
  intro l hl
  rw [d_congr (g := 0) l (fun r hr => mem_piece.mp hf r (by omega)), map_zero, Cochain.zero_apply]

@[simp] theorem d_part (p : ℕ) (f : Cochain K V) :
    d K V (part K V p f) = part K V (p + 1) (d K V f) := by
  ext l
  rw [part_apply]
  split
  · apply d_congr
    intro r hr
    rw [part_apply, ite_eq_left (by omega)]
  · exact mem_piece.mp (d_mem_piece (part_mem p f)) _ ‹_›

@[simp] theorem part_zero_d (f : Cochain K V) : part K V 0 (d K V f) = 0 := by
  ext l
  cases l <;> simp [part_apply]

end
end CharTwo.Bar
