import PhaseTwo.GaloisBlockFiniteSum
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Explicit finite direct product and dimension of a sum of projectors -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K M I : Type} [Field K] [AddCommGroup M] [Module K M]
    (p : I → Module.End K M)
    (idem : ∀ i, (p i).comp (p i) = p i)
    (orth : ∀ {i j}, i ≠ j → (p i).comp (p j) = 0)
    (sep : ∀ {x y}, (∀ i, p i x = p i y) → x = y)
    (fin : ∀ x, (Function.support fun i => p i x).Finite)


def parts (S : Finset I) : LinearMap.range (∑ j ∈ S, p j) →ₗ[K]
    ((i : S) → LinearMap.range (p i.val)) :=
  LinearMap.pi fun i => (p i.val).rangeRestrict.comp
    (LinearMap.range (∑ j ∈ S, p j)).subtype

include idem orth

theorem parts_bijective (S : Finset I) : Function.Bijective (parts p S) := by
  constructor
  · intro x y h
    apply Subtype.ext
    rw [← finite_split p idem orth S x,← finite_split p idem orth S y]
    exact Finset.sum_congr rfl fun i _ => congrArg Subtype.val (congrFun h i)
  intro x
  let y := ∑ i : S, (x i).val
  have hy : y ∈ LinearMap.range (∑ j ∈ S, p j) := by
    rw [finite_range p idem orth]
    exact Submodule.sum_mem _ fun i _ =>
      (Finset.le_sup (f := fun j => LinearMap.range (p j)) i.property) (x i).property
  refine ⟨⟨y,hy⟩,?_⟩
  funext i
  apply Subtype.ext
  change p i.val y = (x i).val
  unfold y
  rw [map_sum,Finset.sum_eq_single i]
  · obtain ⟨t,ht⟩ := (x i).property
    rw [← ht]
    exact LinearMap.congr_fun (idem _) _
  · intro j _ h
    obtain ⟨t,ht⟩ := (x j).property
    rw [← ht]
    exact LinearMap.congr_fun (orth (fun he => h (Subtype.ext he.symm))) t
  exact fun hi => (hi (Finset.mem_univ _)).elim

def finiteEquiv (p : I → Module.End K M) (idem : ∀ i, (p i).comp (p i) = p i)
    (orth : ∀ {i j}, i ≠ j → (p i).comp (p j) = 0) (S : Finset I) :
    LinearMap.range (∑ j ∈ S, p j) ≃ₗ[K] ((i : S) → LinearMap.range (p i.val)) :=
  LinearEquiv.ofBijective (parts p S) (parts_bijective p idem orth S)

theorem finiteEquiv_apply (S : Finset I) (x : LinearMap.range (∑ j ∈ S, p j)) (i : S) :
    (finiteEquiv p idem orth S x i).val = p i.val x.val := rfl

theorem finiteEquiv_symm (S : Finset I) (x : (i : S) → LinearMap.range (p i.val)) :
    ((finiteEquiv p idem orth S).symm x).val = ∑ i : S, (x i).val := by
  let e := finiteEquiv p idem orth S
  let y := e.symm x
  refine (finite_split p idem orth S y).symm.trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg Subtype.val (congrFun (e.apply_symm_apply x) i)
end
end PhaseTwo.GaloisBlock
