import CharTwo.BarFiniteYonedaSplice

/-!
# Yoneda products in the category of finite-dimensional comodules

All four degree cases are defined before passing to classes. Comparison
with module sequences preserves the actual representatives.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

variable [Module.Finite K A]
attribute [local instance] FiniteGroup.dualFinite

namespace Arrow
variable {X Y Z : Rep G}

def comp (b : Arrow Y Z) (a : Arrow X Y) : Arrow X Z :=
  ofLinear (b.linear.comp a.linear)

def add (a b : Arrow X Y) : Arrow X Y := ofLinear (a.linear + b.linear)

def scalar (G : AffineGroup K A) (c : K) : Arrow (Rep.unit G) (Rep.unit G) :=
  ofLinear (Yoneda.Extension.scalar (Dual.augmentation G) c)

theorem comp_apply (b : Arrow Y Z) (a : Arrow X Y) (x : X.V) :
    (b.comp a).val x = b.val (a.val x) := rfl

theorem add_apply (a b : Arrow X Y) (x : X.V) :
    (a.add b).val x = a.val x + b.val x := rfl

theorem scalar_apply (c : K) (x : (Rep.unit G).V) : (scalar G c).val x = c • x := rfl

end Arrow

abbrev Self (G : AffineGroup K A) (n : ℕ) := Seq (Rep.unit G) (Rep.unit G) n

namespace Extension

def reindex (h : p = q) (x : Extension G p) : Extension G q := h ▸ x

def product : {p q : ℕ} → Extension G p → Extension G q → Extension G (p+q)
  | _,_,.zero a,.zero b => .zero (a.comp b)
  | _,_,.zero a,.positive e => reindex (Nat.zero_add _).symm (.positive (e.pushout a))
  | _,_,.positive e,.zero b => .positive (e.pullback b)
  | _,_,.positive e,.positive d => reindex (by omega) (.positive (e.splice d))

def sum : {p : ℕ} → Extension G p → Extension G p → Extension G p
  | _,.zero a,.zero b => .zero (a.add b)
  | _,.positive e,.positive d => .positive (e.baer d)

theorem toAll_reindex (h : p = q) (x : Extension G p) :
    (x.reindex h).toAll = x.toAll.reindex h := by subst q; rfl

theorem toAll_positive (e : Self G p) :
    (positive e).toAll = Yoneda.Extension.positive (ε := Dual.augmentation G) e.toSeq := rfl

theorem toAll_zero (a : Arrow (Rep.unit G) (Rep.unit G)) :
    (zero a).toAll = Yoneda.Extension.zero (ε := Dual.augmentation G) a.linear := rfl

theorem toAll_product (x : Extension G p) (y : Extension G q) :
    (x.product y).toAll = x.toAll.product y.toAll := by
  cases x with
  | zero a =>
    cases y with
    | zero b => rfl
    | positive d => rw [product,toAll_reindex,toAll_positive,toAll_positive,toAll_zero,Seq.toSeq_pushout]; rfl
  | positive e =>
    cases y with
    | zero b => rw [product,toAll_positive,toAll_positive,toAll_zero,Seq.toSeq_pullback]; rfl
    | positive d =>
      rw [product,toAll_reindex,toAll_positive,toAll_positive,toAll_positive,Seq.toSeq_splice]
      rfl

theorem toAll_sum (x y : Extension G p) : (x.sum y).toAll = x.toAll.sum y.toAll := by
  cases x <;> cases y
  · rfl
  · rw [sum,toAll_positive,toAll_positive,toAll_positive,Seq.toSeq_baer]
    rfl

theorem toFinite_product (x : Extension G p) (y : Extension G q) :
    (x.product y).toFinite = x.toFinite.product y.toFinite := FiniteExtension.ext (toAll_product x y)

theorem toFinite_sum (x y : Extension G p) : (x.sum y).toFinite = x.toFinite.sum y.toFinite :=
  FiniteExtension.ext (toAll_sum x y)

variable [CharP K 2]

theorem Same.product {x x' : Extension G p} {y y' : Extension G q}
    (h : x.Same x') (k : y.Same y') : (x.product y).Same (x'.product y') := by
  rw [same_iff,toAll_product,toAll_product]
  exact ((same_iff _ _).mp h).product ((same_iff _ _).mp k)

theorem Same.sum {x x' y y' : Extension G p} (h : x.Same x') (k : y.Same y') :
    (x.sum y).Same (x'.sum y') := by
  rw [same_iff,toAll_sum,toAll_sum]
  exact ((same_iff _ _).mp h).sum ((same_iff _ _).mp k)

def multiply : Classes G p → Classes G q → Classes G (p+q) :=
  Quotient.lift₂ (fun x y => (x.product y).project)
    (fun _ _ _ _ h k => project_eq.mpr (Same.product h k))

def plus : Classes G p → Classes G p → Classes G p :=
  Quotient.lift₂ (fun x y => (x.sum y).project)
    (fun _ _ _ _ h k => project_eq.mpr (Same.sum h k))

theorem forget_multiply (x : Classes G p) (y : Classes G q) :
    forget (multiply x y) = FiniteExtension.multiply (forget x) (forget y) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact congrArg FiniteExtension.project (toFinite_product x y)

theorem forget_plus (x y : Classes G p) :
    forget (plus x y) = FiniteExtension.plus (forget x) (forget y) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact congrArg FiniteExtension.project (toFinite_sum x y)

end Extension

end
end CharTwo.Bar.Yoneda.Rational
