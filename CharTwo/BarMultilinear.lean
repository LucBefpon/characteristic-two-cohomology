import CharTwo.BarRaw
import Mathlib.Algebra.Module.Submodule.Basic

/-! Closure of the sum of normalized bar cochain spaces under the cochain
operations. In particular, the construction uses a direct sum in the
cohomological degree, with no completion. -/

namespace CharTwo.Bar.Raw
noncomputable section
variable {K V : Type*} [Field K] [NonUnitalRing V] [Module K V]
  {f g : List V → K}

/-- Linear in every position of a word, including words of length one. -/
def Multi (f : List V → K) : Prop :=
  ∀ l r : List V, IsLinearMap K (fun x : V => f (l ++ x :: r))

theorem Multi.shift (hf : Multi f) (x : V) : Multi (Raw.shift x f) :=
  fun l r => hf (x :: l) r

theorem Multi.shift_add (hf : Multi f) (x y : V) :
    Raw.shift (x + y) f = Raw.shift x f + Raw.shift y f := by
  funext l
  exact (hf [] l).map_add x y

theorem Multi.shift_smul (hf : Multi f) (a : K) (x : V) :
    Raw.shift (a • x) f = a • Raw.shift x f := by
  funext l
  exact (hf [] l).map_smul a x

private theorem linear_add {a b : V → K} (ha : IsLinearMap K a) (hb : IsLinearMap K b) :
    IsLinearMap K (fun x => a x + b x) := by
  constructor
  · intro x y
    rw [ha.map_add, hb.map_add]
    ring
  · intro c x
    rw [ha.map_smul, hb.map_smul, smul_add]

private theorem linear_mul {a : V → K} (c : K) (ha : IsLinearMap K a) :
    IsLinearMap K (fun x => c * a x) := by
  constructor
  · intro x y
    rw [ha.map_add, mul_add]
  · intro d x
    rw [ha.map_smul, mul_smul_comm]

private theorem linear_zero : IsLinearMap K (fun _ : V => (0 : K)) :=
  ⟨fun _ _ => (zero_add _).symm, fun _ _ => (smul_zero _).symm⟩

theorem multi_zero : Multi (0 : List V → K) := fun _ _ => linear_zero

theorem multi_unit : Multi (unit : List V → K) := by
  intro l r
  cases l <;> exact linear_zero

theorem Multi.add (hf : Multi f) (hg : Multi g) : Multi (f + g) :=
  fun l r => linear_add (hf l r) (hg l r)

theorem Multi.smul (hf : Multi f) (c : K) : Multi (c • f) :=
  fun l r => linear_mul c (hf l r)

theorem Multi.cup (hf : Multi f) (hg : Multi g) : Multi (cup f g) := by
  intro l r
  induction l generalizing f with
  | nil =>
    simp only [List.nil_append, cup_cons]
    refine linear_add (linear_mul (f []) (hg [] r)) ?_
    constructor
    · intro x y
      rw [hf.shift_add, add_cup, Pi.add_apply]
    · intro a x
      rw [hf.shift_smul, smul_cup, Pi.smul_apply]
  | cons z l ih =>
    simp only [List.cons_append, cup_cons]
    exact linear_add (linear_mul (f []) (hg (z :: l) r)) (ih (hf.shift z))

variable [IsScalarTower K V V] [SMulCommClass K V V]

omit [IsScalarTower K V V] in
theorem Multi.prepend (hf : Multi f) (z : V) : Multi (prepend z f) := by
  intro l r
  cases l with
  | nil =>
    simp only [List.nil_append, prepend_cons]
    constructor
    · intro x y
      rw [mul_add]
      exact (hf [] r).map_add _ _
    · intro c x
      rw [mul_smul_comm]
      exact (hf [] r).map_smul _ _
  | cons x l => exact hf (z * x :: l) r

theorem Multi.d (hf : Multi f) : Multi (d f) := by
  intro l r
  induction l generalizing f with
  | nil =>
    simp only [List.nil_append, d_cons]
    apply linear_add
    · constructor
      · intro x y
        rw [hf.shift_add, d_add, Pi.add_apply]
      · intro a x
        rw [hf.shift_smul, d_smul, Pi.smul_apply]
    · cases r with
      | nil => exact linear_zero
      | cons y r =>
        simp only [prepend_cons]
        constructor
        · intro x z
          rw [add_mul]
          exact (hf [] r).map_add _ _
        · intro c x
          rw [smul_mul_assoc]
          exact (hf [] r).map_smul _ _
  | cons z l ih =>
    simp only [List.cons_append, d_cons]
    exact linear_add (ih (hf.shift z)) (hf.prepend z l r)

end

section
variable {K V : Type*} [Field K] {f g : List V → K} {n m : ℕ}

/-- Vanishing on all words longer than the given bound. -/
def Bound (f : List V → K) (n : ℕ) : Prop := ∀ l, n < l.length → f l = 0

theorem Bound.mono (hf : Bound f n) (h : n ≤ m) : Bound f m :=
  fun l hl => hf l (lt_of_le_of_lt h hl)

theorem bound_zero (n : ℕ) : Bound (0 : List V → K) n := fun _ _ => rfl

theorem bound_unit : Bound (unit : List V → K) 0 := by
  intro l hl
  cases l <;> simp_all

theorem Bound.add (hf : Bound f n) (hg : Bound g m) : Bound (f + g) (max n m) := by
  intro l hl
  rw [Pi.add_apply, hf l (by omega), hg l (by omega), zero_add]

theorem Bound.smul (hf : Bound f n) (c : K) : Bound (c • f) n := by
  intro l hl
  rw [Pi.smul_apply, hf l hl, smul_zero]

theorem Bound.shift (hf : Bound f (n + 1)) (x : V) : Bound (shift x f) n :=
  fun l hl => hf (x :: l) (by simpa using hl)

theorem Bound.shift_zero (hf : Bound f 0) (x : V) : Raw.shift x f = 0 := by
  funext l
  exact hf (x :: l) (by simp)

theorem Bound.cup (hf : Bound f n) (hg : Bound g m) : Bound (cup f g) (n + m) := by
  intro l hl
  induction l generalizing n f with
  | nil => simp at hl
  | cons x l ih =>
    rw [cup_cons, hg _ (by omega), mul_zero, zero_add]
    cases n with
    | zero => rw [hf.shift_zero, zero_cup]; rfl
    | succ n =>
      rw [List.length_cons] at hl
      exact ih (hf.shift x) (by omega)

variable [NonUnitalRing V]

theorem Bound.d (hf : Bound f n) : Bound (d f) (n + 1) := by
  intro l hl
  induction l generalizing n f with
  | nil => simp at hl
  | cons x l ih =>
    rw [List.length_cons] at hl
    rw [d_cons]
    have hp : prepend x f l = 0 := by
      cases l with
      | nil => rfl
      | cons y l =>
        rw [List.length_cons] at hl
        exact hf (x * y :: l) (by simp; omega)
    rw [hp, add_zero]
    cases n with
    | zero => rw [hf.shift_zero, d_zero]; rfl
    | succ n => exact ih (hf.shift x) (by omega)

end
end CharTwo.Bar.Raw
