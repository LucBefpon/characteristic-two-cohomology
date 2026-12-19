import CharTwo.BarYonedaZero
import Mathlib.Algebra.Algebra.TransferInstance
import Mathlib.Algebra.Ring.TransferInstance

/-!
# The direct sum of Yoneda classes in all degrees

The underlying type is a bounded family of sequence classes. The ring
laws are transported by the comparison, with the operations identified
below on arbitrary additive generators by Baer sum and splicing.
-/
namespace CharTwo.Bar.Yoneda
open Resolution Extension
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

@[ext] structure Total where
  coeff : ∀ n : ℕ, Classes ε n
  bounded : ∃ N : ℕ, ∀ n ≥ N, coeff n = null ε n

namespace Total
variable [CharP K 2] [Module.Finite K A]

def split (x : augmented ε) : Total ε where
  coeff n := (equiv ε n).symm ⟨component K (V ε) n x,component_mem K (V ε) x n⟩
  bounded := by
    obtain ⟨N,hN⟩ := sum_components x
    refine ⟨N,fun n hn => (null_iff ε n _).mpr ?_⟩
    rw [Equiv.apply_symm_apply]
    change component K (V ε) n x = 0
    rw [← hN,map_sum]
    exact Finset.sum_eq_zero fun j hj =>
      component_other (component_mem K (V ε) x j) (by have := Finset.mem_range.mp hj; omega)

theorem split_coeff (x : augmented ε) (n : ℕ) :
    (equiv ε n ((split ε x).coeff n)).val = component K (V ε) n x :=
  congrArg Subtype.val ((equiv ε n).apply_symm_apply _)

theorem split_injective : Function.Injective (split ε) := by
  intro x y h
  have hc (i : ℕ) : component K (V ε) i (x-y) = 0 := by
    rw [map_sub,← split_coeff,← split_coeff,h,sub_self]
  obtain ⟨N,hN⟩ := sum_components (x-y)
  exact sub_eq_zero.mp (hN.symm.trans (Finset.sum_eq_zero fun i _ => hc i))

theorem split_surjective : Function.Surjective (split ε) := by
  intro z
  obtain ⟨N,hN⟩ := z.bounded
  let b (i : ℕ) := equiv ε i (z.coeff i)
  refine ⟨∑ i ∈ Finset.range N, (b i).val,?_⟩
  apply Total.ext
  funext i
  apply (equiv ε i).injective
  apply Subtype.ext
  rw [split_coeff,map_sum]
  by_cases hi : i < N
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),component_same (b i).property]
    exact fun j _ hj => component_other (b j).property (Ne.symm hj)
  · rw [hN i (le_of_not_gt hi),equiv_null]
    exact Finset.sum_eq_zero fun j hj =>
      component_other (b j).property (by have := Finset.mem_range.mp hj; omega)

def bridge : Total ε ≃ augmented ε :=
  (Equiv.ofBijective (split ε) ⟨split_injective ε,split_surjective ε⟩).symm

instance : Ring (Total ε) := (bridge ε).ring
instance : Algebra K (Total ε) := Equiv.algebra K (bridge ε)

def comparison : Total ε ≃ₐ[K] augmented ε := Equiv.algEquiv K (bridge ε)

theorem component_comparison (x : Total ε) (n : ℕ) :
    component K (V ε) n (comparison ε x) = (equiv ε n (x.coeff n)).val := by
  rw [← split_coeff]
  have he : split ε (comparison ε x) = x := (bridge ε).symm_apply_apply x
  rw [he]

variable {ε} {p q : ℕ}

def incl (x : Classes ε p) : Total ε := split ε (equiv ε p x).val

theorem comparison_incl (x : Classes ε p) : comparison ε (incl x) = (equiv ε p x).val :=
  (bridge ε).apply_symm_apply _

theorem incl_coeff (x : Classes ε p) : (incl x).coeff p = x :=
  (equiv ε p).injective (Subtype.ext ((split_coeff ε _ _).trans
    (component_same (equiv ε p x).property)))

theorem incl_other (x : Classes ε p) (h : q ≠ p) : (incl x).coeff q = null ε q :=
  (null_iff ε q _).mpr ((split_coeff ε _ _).trans (component_other (equiv ε p x).property h))

theorem sum_incl (x : Total ε) :
    ∃ N, ∑ i ∈ Finset.range N, incl (x.coeff i) = x := by
  obtain ⟨N,hN⟩ := sum_components (comparison ε x)
  refine ⟨N,(comparison ε).injective ?_⟩
  rw [map_sum]
  simpa only [comparison_incl,component_comparison] using hN

theorem add_coeff (x y : Total ε) (n : ℕ) : (x+y).coeff n = plus (x.coeff n) (y.coeff n) := by
  apply (equiv ε n).injective
  apply Subtype.ext
  rw [equiv_plus,← component_comparison,← component_comparison,← component_comparison,map_add,map_add]

theorem incl_plus (x y : Classes ε p) : incl (plus x y) = incl x + incl y := by
  apply (comparison ε).injective
  rw [map_add,comparison_incl,comparison_incl,comparison_incl,equiv_plus]

theorem incl_multiply (x : Classes ε p) (y : Classes ε q) :
    incl (multiply x y) = incl x * incl y := by
  apply (comparison ε).injective
  rw [map_mul,comparison_incl,comparison_incl,comparison_incl,equiv_multiply]

theorem incl_product (x : Extension ε p) (y : Extension ε q) :
    incl (x.product y).project = incl x.project * incl y.project := incl_multiply x.project y.project

theorem incl_baer (e d : Self ε p) :
    incl (positive (e.baer d)).project = incl (positive e).project + incl (positive d).project :=
  incl_plus (positive e).project (positive d).project

theorem incl_splice (e : Self ε p) (d : Self ε q) :
    incl (positive (e.splice d)).project = incl (positive e).project * incl (positive d).project := by
  apply (comparison ε).injective
  rw [map_mul,comparison_incl,comparison_incl,comparison_incl]
  exact value_splice e d

theorem incl_scalar (ε : A →ₐ[K] K) (c : K) :
    incl (zero (scalar ε c)).project = algebraMap K (Total ε) c := by
  apply (comparison ε).injective
  rw [comparison_incl,AlgEquiv.commutes]
  exact value_scalar ε c

theorem incl_identity (ε : A →ₐ[K] K) :
    incl (zero (ε := ε) LinearMap.id).project = (1 : Total ε) := by
  apply (comparison ε).injective
  rw [comparison_incl,map_one]
  exact value_identity ε

end Total
end
end CharTwo.Bar.Yoneda
