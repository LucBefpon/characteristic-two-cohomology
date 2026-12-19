import CharTwo.BarFiniteYonedaProduct

/-!
# The direct sum of finite Yoneda classes

The carrier consists of bounded families of finite diagram classes,
with support measured against split exact sequences. Forgetful
comparison transports the ring laws. Products and sums are identified
on the generators with the operations on finite sequences.
-/

namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
    {ε : A →ₐ[K] K} {X Y X' Y' Z : Obj A} {p q n : ℕ}

namespace FiniteExtension

@[ext] structure Graded (ε : A →ₐ[K] K) where
  coeff : ∀ n : ℕ, Classes ε n
  bounded : ∃ N : ℕ, ∀ n ≥ N, coeff n = null ε n

namespace Graded

def toTotal (x : Graded ε) : Total ε where
  coeff q := forget (x.coeff q)
  bounded := by
    obtain ⟨N,hN⟩ := x.bounded
    exact ⟨N,fun q hq => congrArg forget (hN q hq)⟩

variable [CharP K 2] [Module.Finite K A]

def ofTotal (x : Total ε) : Graded ε where
  coeff q := (equivalence ε q).symm (x.coeff q)
  bounded := by
    obtain ⟨N,hN⟩ := x.bounded
    refine ⟨N,fun q hq => (equivalence ε q).injective ?_⟩
    rw [Equiv.apply_symm_apply,hN q hq]
    rfl

variable (ε)

def bridge : Graded ε ≃ Total ε where
  toFun := toTotal
  invFun := ofTotal
  left_inv x := Graded.ext (funext fun q => (equivalence ε q).symm_apply_apply (x.coeff q))
  right_inv x := Total.ext (funext fun q => (equivalence ε q).apply_symm_apply (x.coeff q))

instance : Ring (Graded ε) := (bridge ε).ring
instance : Algebra K (Graded ε) := Equiv.algebra K (bridge ε)

def comparison : Graded ε ≃ₐ[K] Total ε := Equiv.algEquiv K (bridge ε)

def barAlgebra : Graded ε ≃ₐ[K] augmented ε := (comparison ε).trans (Total.comparison ε)

variable {ε}

theorem comparison_coeff (x : Graded ε) (n : ℕ) :
    (comparison ε x).coeff n = forget (x.coeff n) := rfl

theorem component_bar (x : Graded ε) (n : ℕ) :
    component K (V ε) n (barAlgebra ε x) = (bar ε n (x.coeff n)).val :=
  Total.component_comparison ε (comparison ε x) _

def incl (x : Classes ε n) : Graded ε := (comparison ε).symm (Total.incl (forget x))

theorem comparison_incl (x : Classes ε n) :
    comparison ε (incl x) = Total.incl (forget x) := (comparison ε).apply_symm_apply _

theorem bar_incl (x : Classes ε n) : barAlgebra ε (incl x) = (bar ε n x).val := by
  change Total.comparison ε (comparison ε (incl x)) = _
  rw [comparison_incl,Total.comparison_incl]
  rfl

theorem incl_coeff (x : Classes ε n) : (incl x).coeff n = x := by
  apply (forget_bijective ε n).1
  rw [← comparison_coeff,comparison_incl,Total.incl_coeff]

theorem incl_other (x : Classes ε p) (h : q ≠ p) : (incl x).coeff q = null ε q := by
  apply (forget_bijective ε q).1
  rw [← comparison_coeff,comparison_incl,Total.incl_other _ h,forget_null]

theorem incl_injective (ε : A →ₐ[K] K) (n : ℕ) : Function.Injective (incl (ε := ε) (n := n)) :=
  Function.LeftInverse.injective (show Function.LeftInverse (fun z : Graded ε => z.coeff n) incl from
    incl_coeff)

theorem sum_incl (x : Graded ε) : ∃ N, ∑ i ∈ Finset.range N, incl (x.coeff i) = x := by
  obtain ⟨N,hN⟩ := Total.sum_incl (comparison ε x)
  refine ⟨N,(comparison ε).injective ?_⟩
  simpa only [map_sum,comparison_incl,comparison_coeff] using hN

theorem incl_plus (x y : Classes ε p) : incl (plus x y) = incl x + incl y := by
  apply (comparison ε).injective
  rw [map_add,comparison_incl,comparison_incl,comparison_incl,forget_plus,Total.incl_plus]

theorem add_coeff (x y : Graded ε) (q : ℕ) : (x+y).coeff q = plus (x.coeff q) (y.coeff q) := by
  apply (forget_bijective ε q).1
  rw [← comparison_coeff,map_add,Total.add_coeff,comparison_coeff,comparison_coeff,forget_plus]

theorem incl_multiply (x : Classes ε p) (y : Classes ε q) :
    incl (multiply x y) = incl x * incl y := by
  apply (comparison ε).injective
  rw [map_mul,comparison_incl,comparison_incl,comparison_incl,forget_multiply,Total.incl_multiply]

theorem incl_product (x : FiniteExtension ε p) (y : FiniteExtension ε q) :
    incl (x.product y).project = incl x.project * incl y.project := incl_multiply x.project y.project

theorem incl_sum (x y : FiniteExtension ε n) :
    incl (x.sum y).project = incl x.project + incl y.project := incl_plus x.project y.project

theorem incl_baer (e d : FiniteSelf ε p) :
    incl (positive (e.baer d)).project = incl (positive e).project + incl (positive d).project :=
  incl_sum (positive e) (positive d)

theorem incl_splice (e : FiniteSelf ε p) (d : FiniteSelf ε q) :
    incl (positive (e.splice d)).project = incl (positive e).project * incl (positive d).project := by
  apply (barAlgebra ε).injective
  rw [map_mul,bar_incl,bar_incl,bar_incl,bar_splice]

theorem incl_scalar (ε : A →ₐ[K] K) (c : K) :
    incl (zero (Extension.scalar ε c)).project = algebraMap K (Graded ε) c := by
  apply (comparison ε).injective
  rw [comparison_incl,AlgEquiv.commutes]
  exact Total.incl_scalar ε c

theorem incl_identity (ε : A →ₐ[K] K) :
    incl (zero (ε := ε) LinearMap.id).project = (1 : Graded ε) := by
  apply (comparison ε).injective
  rw [comparison_incl,map_one]
  exact Total.incl_identity ε

theorem incl_pushout (e : FiniteSelf ε p) (c : K) :
    incl (positive (e.pushout (Extension.scalar ε c))).project = c • incl (positive e).project := by
  apply (barAlgebra ε).injective
  rw [map_smul,bar_incl,bar_incl,bar_pushout]

end Graded
end FiniteExtension

end
end CharTwo.Bar.Yoneda
