import CharTwo.BarFiniteYonedaOperations

/-!
# Splicing and addition on the finite quotient

Operations are defined on finite sequence representatives and proved
compatible with the equivalence relation generated inside the finite
subcategory. Forgetting finite generation preserves both operations.
-/

namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
    {ε : A →ₐ[K] K} {X Y X' Y' Z : Obj A} {p q n : ℕ}

namespace FiniteExtension

def product (x : FiniteExtension ε p) (y : FiniteExtension ε q) : FiniteExtension ε (p+q) :=
  ⟨x.val.product y.val,x.terms.product y.terms⟩

def sum (x y : FiniteExtension ε p) : FiniteExtension ε p :=
  ⟨x.val.sum y.val,x.terms.sum y.terms⟩

def trivial (ε : A →ₐ[K] K) (n : ℕ) : FiniteExtension ε n :=
  ⟨Extension.trivial ε n,Extension.FiniteTerms.trivial_finite ε n⟩

def null (ε : A →ₐ[K] K) (n : ℕ) : Classes ε n := (trivial ε n).project

theorem forget_null (ε : A →ₐ[K] K) (n : ℕ) : forget (null ε n) = Extension.null ε n := rfl

variable [CharP K 2] [Module.Finite K A]

theorem Same.product {x x' : FiniteExtension ε p} {y y' : FiniteExtension ε q}
    (h : x.Same x') (k : y.Same y') : (x.product y).Same (x'.product y') :=
  same_iff.mpr (h.forget.product k.forget)

theorem Same.sum {x x' y y' : FiniteExtension ε n} (h : x.Same x') (k : y.Same y') :
    (x.sum y).Same (x'.sum y') :=
  same_iff.mpr (h.forget.sum k.forget)

def multiply : Classes ε p → Classes ε q → Classes ε (p+q) :=
  Quotient.lift₂ (fun x y => (x.product y).project)
    (fun _ _ _ _ h k => project_eq.mpr (Same.product h k))

def plus : Classes ε p → Classes ε p → Classes ε p :=
  Quotient.lift₂ (fun x y => (x.sum y).project)
    (fun _ _ _ _ h k => project_eq.mpr (Same.sum h k))

theorem multiply_project (x : FiniteExtension ε p) (y : FiniteExtension ε q) :
    multiply x.project y.project = (x.product y).project := rfl

theorem plus_project (x y : FiniteExtension ε p) : plus x.project y.project = (x.sum y).project := rfl

theorem forget_multiply (x : Classes ε p) (y : Classes ε q) :
    forget (multiply x y) = Extension.multiply (forget x) (forget y) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  rfl

theorem forget_plus (x y : Classes ε p) :
    forget (plus x y) = Extension.plus (forget x) (forget y) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  rfl

theorem bar_multiply (x : Classes ε p) (y : Classes ε q) :
    (bar ε (p+q) (multiply x y)).val = (bar ε p x).val * (bar ε q y).val := by
  change (Extension.equiv ε (p+q) (forget (multiply x y))).val = _
  rw [forget_multiply]
  exact Extension.equiv_multiply _ _

theorem bar_plus (x y : Classes ε p) :
    (bar ε p (plus x y)).val = (bar ε p x).val + (bar ε p y).val := by
  change (Extension.equiv ε p (forget (plus x y))).val = _
  rw [forget_plus]
  exact Extension.equiv_plus _ _

theorem bar_splice (e : FiniteSelf ε p) (d : FiniteSelf ε q) :
    (bar ε _ (positive (e.splice d)).project).val =
      (bar ε _ (positive e).project).val * (bar ε _ (positive d).project).val :=
  Extension.value_splice e.val d.val

theorem bar_baer (e d : FiniteSelf ε p) :
    (bar ε _ (positive (e.baer d)).project).val =
      (bar ε _ (positive e).project).val + (bar ε _ (positive d).project).val :=
  Extension.value_sum (.positive e.val) (.positive d.val)

theorem bar_pushout (e : FiniteSelf ε p) (c : K) :
    (bar ε _ (positive (e.pushout (Extension.scalar ε c))).project).val =
      c • (bar ε _ (positive e).project).val := Extension.value_scalar_pushout e.val c

end FiniteExtension

end
end CharTwo.Bar.Yoneda
