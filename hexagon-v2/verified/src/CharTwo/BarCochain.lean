import CharTwo.BarMultilinear
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The normalized bar DGA

For the nonunital augmentation ideal `V` of an augmented `K`-algebra,
the underlying space is the direct sum over `n` of the spaces of
multilinear forms on `V^n`. Bar cochains multiply by concatenation,
so the cochain algebra need not be commutative.
-/
namespace CharTwo.Bar
noncomputable section
variable (K V : Type*) [Field K] [NonUnitalRing V] [Module K V]

def cochains : Submodule K (List V → K) where
  carrier := {f | Raw.Multi f ∧ ∃ n, Raw.Bound f n}
  zero_mem' := ⟨Raw.multi_zero, 0, Raw.bound_zero _⟩
  add_mem' := by
    rintro f g ⟨hf, n, hn⟩ ⟨hg, m, hm⟩
    exact ⟨hf.add hg, _, hn.add hm⟩
  smul_mem' := by
    rintro a f ⟨hf, n, hn⟩
    exact ⟨hf.smul a, n, hn.smul a⟩

abbrev Cochain := ↥(cochains K V)

namespace Cochain
variable {K V}

instance : CoeFun (Cochain K V) (fun _ => List V → K) := ⟨Subtype.val⟩

theorem multi (f : Cochain K V) : Raw.Multi f.val := f.property.1

theorem bounded (f : Cochain K V) : ∃ n, Raw.Bound f.val n := f.property.2

@[ext] theorem ext {f g : Cochain K V} (h : ∀ l, f l = g l) : f = g :=
  Subtype.ext (funext h)

instance : One (Cochain K V) := ⟨⟨Raw.unit, Raw.multi_unit, 0, Raw.bound_unit⟩⟩

instance : Mul (Cochain K V) where
  mul f g := ⟨Raw.cup f.val g.val, f.multi.cup g.multi, by
    obtain ⟨n, hn⟩ := f.bounded
    obtain ⟨m, hm⟩ := g.bounded
    exact ⟨n + m, hn.cup hm⟩⟩

instance : Ring (Cochain K V) where
  __ := (inferInstance : AddCommGroup (Cochain K V))
  mul_assoc _ _ _ := Subtype.ext (Raw.cup_assoc _ _ _)
  one_mul _ := Subtype.ext (Raw.unit_cup _)
  mul_one _ := Subtype.ext (Raw.cup_unit _)
  zero_mul _ := Subtype.ext (Raw.zero_cup _)
  mul_zero _ := Subtype.ext (Raw.cup_zero _)
  left_distrib _ _ _ := Subtype.ext (Raw.cup_add _ _ _)
  right_distrib _ _ _ := Subtype.ext (Raw.add_cup _ _ _)

instance : Algebra K (Cochain K V) :=
  Algebra.ofModule (fun _ _ _ => Subtype.ext (Raw.smul_cup _ _ _))
    (fun _ _ _ => Subtype.ext (Raw.cup_smul _ _ _))

@[simp] theorem zero_apply (l : List V) : (0 : Cochain K V) l = 0 := rfl
@[simp] theorem one_apply (l : List V) : (1 : Cochain K V) l = Raw.unit l := rfl
@[simp] theorem add_apply (f g : Cochain K V) (l : List V) : (f + g) l = f l + g l := rfl
@[simp] theorem sub_apply (f g : Cochain K V) (l : List V) : (f - g) l = f l - g l := rfl
@[simp] theorem smul_apply (a : K) (f : Cochain K V) (l : List V) : (a • f) l = a • f l := rfl
theorem mul_apply (f g : Cochain K V) (l : List V) :
    (f * g) l = Raw.cup f.val g.val l := rfl
theorem algebraMap_apply (a : K) (l : List V) :
    (algebraMap K (Cochain K V) a) l = a * Raw.unit l := rfl

/-- Evaluate the first slot, lowering cohomological degree by one. -/
def shift (x : V) (f : Cochain K V) : Cochain K V :=
  ⟨Raw.shift x f.val, f.multi.shift x, by
    obtain ⟨n, hn⟩ := f.bounded
    exact ⟨n, (hn.mono (Nat.le_succ n)).shift x⟩⟩

@[simp] theorem shift_apply (x : V) (f : Cochain K V) (l : List V) :
    shift x f l = f (x :: l) := rfl

theorem shift_add (x y : V) (f : Cochain K V) :
    shift (x + y) f = shift x f + shift y f := Subtype.ext (f.multi.shift_add _ _)

theorem shift_smul (a : K) (x : V) (f : Cochain K V) :
    shift (a • x) f = a • shift x f := Subtype.ext (f.multi.shift_smul _ _)

theorem mul_cons (f g : Cochain K V) (x : V) (l : List V) :
    (f * g) (x :: l) = f [] * g (x :: l) + (shift x f * g) l := Raw.cup_cons _ _ _ _

@[simp] theorem mul_nil (f g : Cochain K V) : (f * g) [] = f [] * g [] := Raw.cup_nil _ _

end Cochain

variable [IsScalarTower K V V] [SMulCommClass K V V]

/-- On a word of length `q + 1`, sum over the `q` adjacent products. -/
def d : Cochain K V →ₗ[K] Cochain K V where
  toFun f := ⟨Raw.d f.val, f.multi.d, by
    obtain ⟨n, hn⟩ := f.bounded
    exact ⟨n + 1, hn.d⟩⟩
  map_add' _ _ := Subtype.ext (Raw.d_add _ _)
  map_smul' a f := Subtype.ext (Raw.d_smul a f.val)

variable {K V}

theorem d_apply (f : Cochain K V) (l : List V) :
    d K V f l = Raw.d f.val l := rfl

@[simp] theorem d_nil (f : Cochain K V) : d K V f [] = 0 := Raw.d_nil f.val

theorem d_cons (f : Cochain K V) (x : V) (l : List V) :
    d K V f (x :: l) = d K V (Cochain.shift x f) l + Raw.prepend x f.val l :=
  Raw.d_cons _ _ _

@[simp] theorem d_one : d K V 1 = 0 := Subtype.ext Raw.d_unit

@[simp] theorem d_sq [CharP K 2] (f : Cochain K V) : d K V (d K V f) = 0 :=
  Subtype.ext (Raw.d_sq _)

theorem d_mul (f g : Cochain K V) :
    d K V (f * g) = d K V f * g + f * d K V g :=
  Subtype.ext (Raw.d_cup _ _)

@[simp] theorem d_algebraMap (a : K) : d K V (algebraMap K (Cochain K V) a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, d_one, smul_zero]

end
end CharTwo.Bar
