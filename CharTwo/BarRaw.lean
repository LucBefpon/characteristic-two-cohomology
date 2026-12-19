import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Tactic.Ring

/-!
# Normalized bar formulas on words

A cochain is first treated as a function of words. Multilinearity in the
letters and finite support in *length* will be imposed in `BarCochain`.
In characteristic two the signs in the bar differential disappear.
The augmentation terms disappear on the augmentation ideal.
-/

namespace CharTwo.Bar.Raw
noncomputable section
variable {K V : Type*} [Field K]

def shift (x : V) (f : List V → K) (l : List V) : K := f (x :: l)

omit [Field K] in
@[simp] theorem shift_apply (x : V) (f : List V → K) (l : List V) :
    shift x f l = f (x :: l) := rfl

@[simp] theorem shift_zero (x : V) : shift x (0 : List V → K) = 0 := rfl
@[simp] theorem shift_add (x : V) (f g : List V → K) :
    shift x (f + g) = shift x f + shift x g := rfl
@[simp] theorem shift_smul (x : V) (c : K) (f : List V → K) :
    shift x (c • f) = c • shift x f := rfl

def unit : List V → K
  | [] => 1
  | _ :: _ => 0

@[simp] theorem unit_nil : unit ([] : List V) = (1 : K) := rfl
@[simp] theorem unit_cons (x : V) (l : List V) : unit (x :: l) = (0 : K) := rfl
@[simp] theorem shift_unit (x : V) : shift x (unit : List V → K) = 0 := rfl

/-- Deconcatenation convolution. Each cut contributes one term. -/
def cup (f g : List V → K) : List V → K
  | [] => f [] * g []
  | x :: l => f [] * g (x :: l) + cup (shift x f) g l

@[simp] theorem cup_nil (f g : List V → K) : cup f g [] = f [] * g [] := by rw [cup]
theorem cup_cons (f g : List V → K) (x : V) (l : List V) :
    cup f g (x :: l) = f [] * g (x :: l) + cup (shift x f) g l := by rw [cup]
theorem shift_cup (x : V) (f g : List V → K) :
    shift x (cup f g) = f [] • shift x g + cup (shift x f) g := by
  funext l
  exact cup_cons f g x l

@[simp] theorem zero_cup (g : List V → K) : cup 0 g = 0 := by
  funext l
  induction l <;> simp [cup_cons, *]

@[simp] theorem cup_zero (f : List V → K) : cup f 0 = 0 := by
  funext l
  induction l generalizing f <;> simp [cup_cons, *]

@[simp] theorem unit_cup (g : List V → K) : cup unit g = g := by
  funext l
  cases l <;> simp [cup_cons]

@[simp] theorem cup_unit (f : List V → K) : cup f unit = f := by
  funext l
  induction l generalizing f <;> simp [cup_cons, *]

theorem add_cup (f g h : List V → K) : cup (f + g) h = cup f h + cup g h := by
  funext l
  induction l generalizing f g <;> simp [cup_cons, *, add_mul]
  ring

theorem cup_add (f g h : List V → K) : cup f (g + h) = cup f g + cup f h := by
  funext l
  induction l generalizing f <;> simp [cup_cons, *, mul_add]
  ring

theorem smul_cup (a : K) (f g : List V → K) : cup (a • f) g = a • cup f g := by
  funext l
  induction l generalizing f <;> simp [cup_cons, *, smul_eq_mul] <;> ring

theorem cup_smul (a : K) (f g : List V → K) : cup f (a • g) = a • cup f g := by
  funext l
  induction l generalizing f <;> simp [cup_cons, *, smul_eq_mul] <;> ring

theorem cup_assoc (f g h : List V → K) : cup (cup f g) h = cup f (cup g h) := by
  funext l
  induction l generalizing f with
  | nil => simp [mul_assoc]
  | cons x l ih =>
    simp only [cup_cons, cup_nil, shift_cup, add_cup, smul_cup, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ih]
    ring

variable [NonUnitalRing V]

/-- Multiply a new letter onto the leftmost letter of the input. -/
def prepend (x : V) (f : List V → K) : List V → K
  | [] => 0
  | y :: l => f (x * y :: l)

@[simp] theorem prepend_nil (x : V) (f : List V → K) : prepend x f [] = 0 := rfl
@[simp] theorem prepend_cons (x y : V) (f : List V → K) (l : List V) :
    prepend x f (y :: l) = f (x * y :: l) := rfl
@[simp] theorem shift_prepend (x y : V) (f : List V → K) :
    shift y (prepend x f) = shift (x * y) f := rfl

theorem prepend_cup (x : V) (f g : List V → K) :
    prepend x (cup f g) = f [] • prepend x g + cup (prepend x f) g := by
  funext l
  cases l <;> simp [cup_cons]

/-- The normalized bar differential, summing all adjacent products. -/
def d (f : List V → K) : List V → K
  | [] => 0
  | x :: l => d (shift x f) l + prepend x f l

@[simp] theorem d_nil (f : List V → K) : d f [] = 0 := by rw [d]
theorem d_cons (x : V) (f : List V → K) (l : List V) :
    d f (x :: l) = d (shift x f) l + prepend x f l := by rw [d]

@[simp] theorem d_zero : d (0 : List V → K) = 0 := by
  funext l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [d_cons, shift_zero, ih]
    cases l <;> simp

@[simp] theorem d_unit : d (unit : List V → K) = 0 := by
  funext l
  cases l with
  | nil => simp
  | cons x l =>
    rw [d_cons, shift_unit, d_zero]
    cases l <;> simp

theorem d_add (f g : List V → K) : d (f + g) = d f + d g := by
  funext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    simp only [Pi.add_apply, d_cons, shift_add, ih]
    cases l <;> simp only [prepend_nil, prepend_cons, Pi.add_apply] <;> ring

theorem d_smul (a : K) (f : List V → K) : d (a • f) = a • d f := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    simp only [Pi.smul_apply, d_cons, shift_smul, ih]
    cases l <;> simp [mul_add]

theorem d_prepend (x : V) (f : List V → K) :
    d (prepend x f) = prepend x (d f) := by
  funext l
  cases l with
  | nil => simp
  | cons y l =>
    rw [d_cons, shift_prepend, prepend_cons, d_cons]
    cases l <;> simp [mul_assoc]

theorem shift_d (x : V) (f : List V → K) :
    shift x (d f) = d (shift x f) + prepend x f := by
  funext l
  exact d_cons x f l

@[simp] theorem d_sq [CharP K 2] (f : List V → K) : d (d f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [d_cons, shift_d, d_add, d_prepend, Pi.add_apply, ih]
    simp [CharTwo.add_self_eq_zero]

theorem d_cup (f g : List V → K) : d (cup f g) = cup (d f) g + cup f (d g) := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [d_cons, shift_cup, d_add, d_smul, prepend_cup, Pi.add_apply, Pi.add_apply, ih]
    simp only [Pi.add_apply, Pi.smul_apply, cup_cons, shift_d, d_nil, d_cons,
      add_cup, smul_eq_mul]
    ring

end
end CharTwo.Bar.Raw
