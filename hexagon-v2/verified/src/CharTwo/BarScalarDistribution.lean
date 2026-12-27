import CharTwo.BarScalarDist
import CharTwo.BarContract

/-!
# The canonical base change of the distribution algebra

Finite dimensionality of the first kernel lets us extend a dual
basis. As a consequence the extended augmentation ideal is spanned
by the original distributions of augmentation zero.
-/

namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Bar.Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem scalarAug_reduced (x : G.Dist) :
    G.scalarAug L (reduced G.aug x) =
      reduced (G.extendField L).aug (G.scalarDist L x) := by
  apply Subtype.ext
  change G.scalarDist L (x - algebraMap K G.Dist (G.aug x)) =
    G.scalarDist L x - algebraMap L _ ((G.extendField L).aug (G.scalarDist L x))
  rw [map_sub,G.scalarDist_aug,Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one (R := L) (A := (G.extendField L).Dist),
    G.scalarDist_smul,map_one]

variable [Algebra.FiniteType K A]

omit [CharP L 2] [Algebra.FiniteType K A] in
private theorem dist_smul_one (c : L) (x : G.Dist) :
    c • ((1:L) ⊗ₜ[K] x) = c ⊗ₜ[K] x := by
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

private theorem extendDist_exists :
    ∃ e : (L ⊗[K] G.Dist) ≃ₗ[L] (G.extendField L).Dist,
      ∀ x, e ((1:L) ⊗ₜ[K] x) = G.scalarDist L x := by
  let := G.finite_first
  let b := Module.finBasis K G.First
  let b' := (b.baseChange L).map (G.extendFirst L).toLinearEquiv
  let d := b.dualBasis.map (Dual.equiv G.firstGroup).symm
  let d' := b'.dualBasis.map (Dual.equiv (G.extendField L).firstGroup).symm
  have hb (i) : b' i = G.scalarFirst L (b i) := by
    rw [show b' i = G.extendFirst L (b.baseChange L i) from rfl,
      Module.Basis.baseChange_apply,G.extendFirst_one]
  have hd (i) : d' i = G.scalarDist L (d i) := by
    apply (Dual.equiv (G.extendField L).firstGroup).injective
    apply b'.ext
    intro j
    change (b'.dualBasis i) (b' j) = (G.scalarDist L (d i)).lin (b' j)
    rw [Module.Basis.dualBasis_apply,Module.Basis.repr_self,hb,G.scalarDist_apply]
    change _ = algebraMap K L ((b.dualBasis i) (b j))
    rw [Module.Basis.dualBasis_apply,Module.Basis.repr_self]
    simp [Finsupp.single_apply,apply_ite]
  let e := (d.baseChange L).equiv d' (Equiv.refl _)
  have he (i) : e ((1:L) ⊗ₜ[K] d i) = G.scalarDist L (d i) := by
    rw [← Module.Basis.baseChange_apply,Module.Basis.equiv_apply,Equiv.refl_apply,hd]
  refine ⟨e,fun x => ?_⟩
  rw [← d.sum_repr x,TensorProduct.tmul_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul,← Algebra.algebraMap_eq_smul_one,
    ← G.dist_smul_one L,map_smul,he,G.scalarDist_smul]

/-- On distributions the extension of coordinates gives the usual
scalar extension of a finite-dimensional algebra. -/
def extendDist : L ⊗[K] G.Dist ≃ₐ[L] (G.extendField L).Dist := by
  let e := (G.extendDist_exists L).choose
  have he (c : L) (x : G.Dist) : e (c ⊗ₜ[K] x) = c • G.scalarDist L x := by
    rw [← G.dist_smul_one L,map_smul,(G.extendDist_exists L).choose_spec]
  refine AlgEquiv.ofLinearEquiv e ((G.extendDist_exists L).choose_spec 1 |>.trans (map_one _)) ?_
  intro x y
  induction x using TensorProduct.inductionOn with
  | add t u ht hu => rw [add_mul,map_add,map_add,ht,hu,add_mul]
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | add t u ht hu => rw [mul_add,map_add,map_add,ht,hu,mul_add]
    | tmul d b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,he,he,he,map_mul,smul_mul_assoc,
        mul_smul_comm,mul_smul]

theorem extendDist_tmul (c : L) (x : G.Dist) :
    G.extendDist L (c ⊗ₜ[K] x) = c • G.scalarDist L x := by
  rw [← G.dist_smul_one L,map_smul,(show G.extendDist L ((1:L) ⊗ₜ[K] x) = _
    from (G.extendDist_exists L).choose_spec x)]

theorem extendDist_aug (c : L) (x : G.Dist) :
    (G.extendField L).aug (G.extendDist L (c ⊗ₜ[K] x)) = c * algebraMap K L (G.aug x) := by
  rw [G.extendDist_tmul,map_smul,G.scalarDist_aug,smul_eq_mul]

theorem scalarAug_span (x : (G.extendField L).Aug) :
    x ∈ Submodule.span L (Set.range (G.scalarAug L)) := by
  have hx : reduced (G.extendField L).aug x.val = x := by
    apply Subtype.ext
    rw [reduced_val,show (G.extendField L).aug x.val = 0 from x.property,map_zero,sub_zero]
  rw [← hx]
  obtain ⟨t,ht⟩ := (G.extendDist L).surjective x.val
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => rw [map_add,map_add]; exact Submodule.add_mem _ ht hu
  | tmul c a =>
    rw [G.extendDist_tmul,map_smul,← G.scalarAug_reduced]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

end
end CharTwo.AffineGroup
