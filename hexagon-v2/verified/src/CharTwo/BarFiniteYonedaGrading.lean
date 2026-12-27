import CharTwo.BarFiniteYonedaTotal

/-!
# Homogeneous subspaces of the finite Yoneda algebra

The degree-n subspace consists of single diagram classes of that
degree. This agrees both with support in degree n and with the
cohomological grading under comparison.
-/

namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
    {ε : A →ₐ[K] K} {X Y X' Y' Z : Obj A} {p q n : ℕ}

namespace FiniteExtension.Graded
variable [CharP K 2] [Module.Finite K A]

theorem incl_null (ε : A →ₐ[K] K) (n : ℕ) : incl (null ε n) = 0 := by
  apply (barAlgebra ε).injective
  rw [bar_incl,map_zero]
  exact Extension.equiv_null ε n

private theorem reindex_incl (h : p = q) (x : Classes ε p) :
    ∃ y : Classes ε q, incl y = incl x := by
  subst q
  exact ⟨x,rfl⟩

def grade (ε : A →ₐ[K] K) (n : ℕ) : Submodule K (Graded ε) where
  carrier := Set.range (incl (ε := ε) (n := n))
  zero_mem' := ⟨null ε n,incl_null ε n⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨plus x y,incl_plus x y⟩
  smul_mem' := by
    rintro c _ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := reindex_incl (Nat.zero_add n)
      (multiply (zero (Extension.scalar ε c)).project x)
    rw [incl_multiply,incl_scalar,← Algebra.smul_def] at hz
    exact ⟨z,hz⟩

theorem mem_grade {z : Graded ε} : z ∈ grade ε n ↔ ∃ x : Classes ε n, incl x = z := Iff.rfl

theorem grade_rep {z : Graded ε} :
    z ∈ grade ε n ↔ ∃ e : FiniteExtension ε n, incl e.project = z := by
  rw [mem_grade]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨e,rfl⟩ := Quotient.exists_rep x
    exact ⟨e,rfl⟩
  exact fun ⟨x,hx⟩ => ⟨x.project,hx⟩

theorem grade_support {z : Graded ε} :
    z ∈ grade ε n ↔ ∀ m, m ≠ n → z.coeff m = null ε m := by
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

def gradeEquiv (ε : A →ₐ[K] K) (n : ℕ) : Classes ε n ≃ ↥(grade ε n) where
  toFun x := ⟨incl x,⟨x,rfl⟩⟩
  invFun z := z.val.coeff n
  left_inv := incl_coeff
  right_inv z := by
    obtain ⟨z,hz⟩ := z
    obtain ⟨x,rfl⟩ := mem_grade.mp hz
    exact Subtype.ext (congrArg incl (incl_coeff x))

theorem bar_degree (z : Graded ε) :
    barAlgebra ε z ∈ degree K (V ε) n ↔ z ∈ grade ε n := by
  rw [mem_grade]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (bar ε n).surjective ⟨_,h⟩
    exact ⟨x,(barAlgebra ε).injective ((bar_incl x).trans (congrArg Subtype.val hx))⟩
  rintro ⟨x,rfl⟩
  rw [bar_incl]
  exact (bar ε n x).property

theorem comparison_degree (z : Graded ε) :
    (∃ a : Extension.Classes ε n, Total.incl a = comparison ε z) ↔ z ∈ grade ε n := by
  rw [mem_grade]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨x,rfl⟩ := (forget_bijective ε n).2 a
    exact ⟨x,(comparison ε).injective ((comparison_incl x).trans ha)⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,(comparison_incl x).symm⟩

theorem grade_mul {x y : Graded ε} (hx : x ∈ grade ε p) (hy : y ∈ grade ε q) :
    x*y ∈ grade ε (p+q) := by
  obtain ⟨a,rfl⟩ := mem_grade.mp hx
  obtain ⟨b,rfl⟩ := mem_grade.mp hy
  exact ⟨multiply a b,incl_multiply a b⟩

end FiniteExtension.Graded

end
end CharTwo.Bar.Yoneda
