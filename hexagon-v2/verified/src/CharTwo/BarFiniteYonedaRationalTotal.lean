import CharTwo.BarFiniteYonedaPullback

/-!
# The direct sum of finite rational self-extension classes

Support is measured against split rational sequences. The comparison
with distribution modules transfers the algebra laws. On homogeneous
generators these operations are the actual Baer sum and Yoneda splice.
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


def splitRow (X : Rep G) : Row X X :=
  Row.ofShort (split X.obj) ((split X.obj).finite_of_ends X.finite X.finite)

def splitSequence (X : Rep G) : (n : ℕ) → Seq X X n
  | 0 => .one (splitRow X)
  | n+1 => .cons (splitRow X) (splitSequence X n)

theorem splitSequence_forget (X : Rep G) (n : ℕ) :
    (splitSequence X n).toSeq = splitSeq X.obj n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Yoneda.Seq.cons (split X.obj)) ih

namespace Extension

variable (G)

def trivial : (n : ℕ) → Extension G n
  | 0 => .zero (Arrow.ofLinear 0)
  | n+1 => .positive (splitSequence (Rep.unit G) n)

def null (n : ℕ) : Classes G n := (trivial G n).project

theorem trivial_forget (n : ℕ) : (trivial G n).toAll = Yoneda.Extension.trivial ε n := by
  cases n with
  | zero => rfl
  | succ n => rw [trivial,toAll_positive,splitSequence_forget]; rfl

theorem forget_null (n : ℕ) : forget (null G n) = FiniteExtension.null ε n :=
  congrArg FiniteExtension.project (FiniteExtension.ext (trivial_forget G n))

@[ext] structure Graded (G : AffineGroup K A) [Module.Finite K A] where
  coeff : ∀ n : ℕ, Classes G n
  bounded : ∃ N : ℕ, ∀ n ≥ N, coeff n = null G n

namespace Graded
variable {G}

def toFinite (x : Graded G) : FiniteExtension.Graded ε where
  coeff q := forget (x.coeff q)
  bounded := by
    obtain ⟨N,hN⟩ := x.bounded
    exact ⟨N,fun q hq => (congrArg forget (hN q hq)).trans (forget_null G q)⟩

variable [CharP K 2]

def ofFinite (x : FiniteExtension.Graded ε) : Graded G where
  coeff q := (equivalence G q).symm (x.coeff q)
  bounded := by
    obtain ⟨N,hN⟩ := x.bounded
    refine ⟨N,fun q hq => (equivalence G q).injective ?_⟩
    rw [Equiv.apply_symm_apply,hN q hq]
    exact (forget_null G q).symm

variable (G)

def bridge : Graded G ≃ FiniteExtension.Graded ε where
  toFun := toFinite
  invFun := ofFinite
  left_inv x := Graded.ext (funext fun q => (equivalence G q).symm_apply_apply (x.coeff q))
  right_inv x := FiniteExtension.Graded.ext (funext fun q => (equivalence G q).apply_symm_apply (x.coeff q))

instance : Ring (Graded G) := (bridge G).ring
instance : Algebra K (Graded G) := Equiv.algebra K (bridge G)

def comparison : Graded G ≃ₐ[K] FiniteExtension.Graded ε := Equiv.algEquiv K (bridge G)

def all : Graded G ≃ₐ[K] Total ε := (comparison G).trans (FiniteExtension.Graded.comparison ε)

def barAlgebra : Graded G ≃ₐ[K] augmented ε := (all G).trans (Total.comparison ε)

variable {G}

theorem comparison_coeff (x : Graded G) (n : ℕ) :
    (comparison G x).coeff n = forget (x.coeff n) := rfl

theorem all_coeff (x : Graded G) (n : ℕ) :
    (all G x).coeff n = allClasses G n (x.coeff n) := rfl

theorem component_bar (x : Graded G) (n : ℕ) :
    component K (Resolution.V ε) n (barAlgebra G x) = (bar G n (x.coeff n)).val :=
  Total.component_comparison ε (all G x) _

def incl (x : Classes G n) : Graded G := (comparison G).symm (FiniteExtension.Graded.incl (forget x))

theorem comparison_incl (x : Classes G n) :
    comparison G (incl x) = FiniteExtension.Graded.incl (forget x) :=
  (comparison G).apply_symm_apply _

theorem all_incl (x : Classes G n) : all G (incl x) = Total.incl (allClasses G n x) := by
  change FiniteExtension.Graded.comparison ε (comparison G (incl x)) = _
  rw [comparison_incl,FiniteExtension.Graded.comparison_incl]
  rfl

theorem all_project (e : Extension G n) :
    all G (incl e.project) = Total.incl e.toAll.project := all_incl e.project

theorem bar_incl (x : Classes G n) : barAlgebra G (incl x) = (bar G n x).val := by
  change Total.comparison ε (all G (incl x)) = _
  rw [all_incl,Total.comparison_incl]
  rfl

theorem bar_project (e : Extension G n) : barAlgebra G (incl e.project) = e.toAll.value :=
  bar_incl e.project

theorem incl_coeff (x : Classes G n) : (incl x).coeff n = x := by
  apply forget_bijective.1
  rw [← comparison_coeff,comparison_incl,FiniteExtension.Graded.incl_coeff]

theorem incl_other (x : Classes G p) (h : q ≠ p) : (incl x).coeff q = null G q := by
  apply forget_bijective.1
  rw [← comparison_coeff,comparison_incl,FiniteExtension.Graded.incl_other _ h,forget_null]

theorem incl_injective (G : AffineGroup K A) (n : ℕ) : Function.Injective (incl (G := G) (n := n)) :=
  Function.LeftInverse.injective (show Function.LeftInverse (fun z : Graded G => z.coeff n) incl from
    incl_coeff)

theorem sum_incl (x : Graded G) : ∃ N, ∑ i ∈ Finset.range N, incl (x.coeff i) = x := by
  obtain ⟨N,hN⟩ := FiniteExtension.Graded.sum_incl (comparison G x)
  refine ⟨N,(comparison G).injective ?_⟩
  simpa only [map_sum,comparison_incl,comparison_coeff] using hN

theorem incl_plus (x y : Classes G p) : incl (plus x y) = incl x + incl y := by
  apply (comparison G).injective
  rw [map_add,comparison_incl,comparison_incl,comparison_incl,forget_plus,FiniteExtension.Graded.incl_plus]

theorem add_coeff (x y : Graded G) (q : ℕ) : (x+y).coeff q = plus (x.coeff q) (y.coeff q) := by
  apply forget_bijective.1
  rw [← comparison_coeff,map_add,FiniteExtension.Graded.add_coeff,comparison_coeff,comparison_coeff,forget_plus]

theorem incl_multiply (x : Classes G p) (y : Classes G q) :
    incl (multiply x y) = incl x * incl y := by
  apply (comparison G).injective
  rw [map_mul,comparison_incl,comparison_incl,comparison_incl,forget_multiply,
    FiniteExtension.Graded.incl_multiply]

theorem incl_product (x : Extension G p) (y : Extension G q) :
    incl (x.product y).project = incl x.project * incl y.project := incl_multiply x.project y.project

theorem incl_sum (x y : Extension G n) :
    incl (x.sum y).project = incl x.project + incl y.project := incl_plus x.project y.project

theorem incl_baer (e d : Self G p) :
    incl (positive (e.baer d)).project = incl (positive e).project + incl (positive d).project :=
  incl_sum (positive e) (positive d)

theorem incl_splice (e : Self G p) (d : Self G q) :
    incl (positive (e.splice d)).project = incl (positive e).project * incl (positive d).project := by
  apply (all G).injective
  rw [map_mul,all_project,all_project,all_project,toAll_positive,toAll_positive,toAll_positive,
    Seq.toSeq_splice]
  exact Total.incl_splice _ _

variable (G)

theorem incl_scalar (c : K) : incl (zero (Arrow.scalar G c)).project = algebraMap K (Graded G) c := by
  apply (all G).injective
  rw [all_project,AlgEquiv.commutes]
  exact Total.incl_scalar ε c

theorem incl_identity : incl (zero (Arrow.id (Rep.unit G))).project = (1 : Graded G) := by
  apply (all G).injective
  rw [all_project,map_one]
  exact Total.incl_identity ε

variable {G}

theorem incl_pushout (e : Self G p) (c : K) :
    incl (positive (e.pushout (Arrow.scalar G c))).project = c • incl (positive e).project := by
  apply (barAlgebra G).injective
  rw [map_smul,bar_project,bar_project,toAll_positive,toAll_positive,Seq.toSeq_pushout]
  exact Yoneda.Extension.value_scalar_pushout (K := K) (show Yoneda.Self ε p from e.toSeq) c

end Graded
end Extension

end
end CharTwo.Bar.Yoneda.Rational
