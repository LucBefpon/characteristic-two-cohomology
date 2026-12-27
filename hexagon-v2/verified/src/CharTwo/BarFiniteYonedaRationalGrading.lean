import CharTwo.BarFiniteYonedaRationalTotal

/-!
# The grading by length of finite rational extensions

A family is homogeneous of degree n precisely when it is represented
by a single extension of that length. The characterization survives
comparison with finite, arbitrary and bar presentations.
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
local notation "ε" => Dual.augmentation G

namespace Extension.Graded
variable [CharP K 2]

theorem incl_null (G : AffineGroup K A) (n : ℕ) : incl (null G n) = 0 := by
  apply (comparison G).injective
  rw [comparison_incl,map_zero,forget_null,FiniteExtension.Graded.incl_null]

private theorem reindex_incl (h : p = q) (x : Classes G p) :
    ∃ y : Classes G q, incl y = incl x := by
  subst q
  exact ⟨x,rfl⟩

def grade (G : AffineGroup K A) (n : ℕ) : Submodule K (Graded G) where
  carrier := Set.range (incl (G := G) (n := n))
  zero_mem' := ⟨null G n,incl_null G n⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨plus x y,incl_plus x y⟩
  smul_mem' := by
    rintro c _ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := reindex_incl (Nat.zero_add n) (multiply (zero (Arrow.scalar G c)).project x)
    rw [incl_multiply,incl_scalar,← Algebra.smul_def] at hz
    exact ⟨z,hz⟩

theorem mem_grade {z : Graded G} : z ∈ grade G n ↔ ∃ x : Classes G n, incl x = z := Iff.rfl

theorem grade_rep {z : Graded G} : z ∈ grade G n ↔ ∃ e : Extension G n, incl e.project = z := by
  rw [mem_grade]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨e,rfl⟩ := Quotient.exists_rep x
    exact ⟨e,rfl⟩
  exact fun ⟨x,hx⟩ => ⟨x.project,hx⟩

theorem grade_support {z : Graded G} :
    z ∈ grade G n ↔ ∀ m, m ≠ n → z.coeff m = null G m := by
  rw [mem_grade]
  constructor
  · rintro ⟨x,rfl⟩ m hm
    exact incl_other x hm
  intro h
  refine ⟨z.coeff n,Graded.ext (funext fun m => ?_)⟩
  by_cases hm : m = n
  · subst m
    exact incl_coeff _
  · exact (incl_other _ hm).trans (h m hm).symm

def gradeEquiv (G : AffineGroup K A) (n : ℕ) : Classes G n ≃ ↥(grade G n) where
  toFun x := ⟨incl x,⟨x,rfl⟩⟩
  invFun z := z.val.coeff n
  left_inv := incl_coeff
  right_inv z := by
    obtain ⟨z,hz⟩ := z
    obtain ⟨x,rfl⟩ := mem_grade.mp hz
    exact Subtype.ext (congrArg incl (incl_coeff x))

theorem comparison_degree (z : Graded G) :
    comparison G z ∈ FiniteExtension.Graded.grade ε n ↔ z ∈ grade G n := by
  rw [FiniteExtension.Graded.grade_support,grade_support]
  simp only [comparison_coeff,← forget_null,forget_bijective.injective.eq_iff]

theorem all_degree (z : Graded G) :
    (∃ a : Yoneda.Extension.Classes ε n, Total.incl a = all G z) ↔ z ∈ grade G n :=
  (FiniteExtension.Graded.comparison_degree _).trans (comparison_degree z)

theorem bar_degree (z : Graded G) :
    barAlgebra G z ∈ degree K (Resolution.V ε) n ↔ z ∈ grade G n :=
  (FiniteExtension.Graded.bar_degree _).trans (comparison_degree z)

theorem grade_mul {x y : Graded G} (hx : x ∈ grade G p) (hy : y ∈ grade G q) :
    x*y ∈ grade G (p+q) := by
  obtain ⟨a,rfl⟩ := mem_grade.mp hx
  obtain ⟨b,rfl⟩ := mem_grade.mp hy
  exact ⟨multiply a b,incl_multiply a b⟩

end Extension.Graded

end
end CharTwo.Bar.Yoneda.Rational
