import CharTwo.BarScalarDGA
import CharTwo.BarRational
import CharTwo.LocalScalarCone

/-!
# Conjugation of distributions under extension of scalars

Extend a basis of the original augmentation ideal. In this basis the
conjugation matrices on the normalized bar complex agree at every
point over every test algebra.
-/

namespace CharTwo
noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace Bar.Change.Semilinear
variable {K V L W β : Type} [Field K] [Field L] [Algebra K L] [NonUnitalRing V] [Module K V]
    [NonUnitalRing W] [Module L W] {j : Change K L V W} (h : j.Semilinear)
    [Fintype β] (b : Module.Basis β K V)

private theorem independent :
    LinearIndependent L (j.into ∘ b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨u,hu⟩ := j.lift (b.coord i)
  have he := congrArg u hc
  rw [map_sum,map_zero,Finset.sum_eq_single i] at he
  · simpa [map_smul,hu,Module.Basis.coord_apply,Module.Basis.repr_self] using he
  · intro k _ hk
    simp [map_smul,hu,Module.Basis.coord_apply,Module.Basis.repr_self,hk]
  · simp

include h in
private theorem spanning : ⊤ ≤ Submodule.span L (Set.range (j.into ∘ b)) := by
  have hle : Submodule.span L (Set.range j.into) ≤
      Submodule.span L (Set.range (j.into ∘ b)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    let i : V →+ W := {
      toFun := j.into
      map_add' := h.add
      map_zero' := by
        have hz := h.add 0 0
        rw [zero_add] at hz
        exact add_left_cancel (hz.symm.trans (add_zero _).symm) }
    change i x ∈ _
    rw [← b.sum_repr x,map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    change j.into (_ • b k) ∈ _
    rw [h.smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)
  exact fun x _ => hle (j.span x)

def extendBasis : Module.Basis β L W :=
  Module.Basis.mk (independent (j := j) b) (h.spanning b)

theorem extendBasis_apply (i : β) : h.extendBasis b i = j.into (b i) :=
  Module.Basis.mk_apply _ _ i

end Bar.Change.Semilinear

namespace AffineGroup
variable {K A β : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]
    [Fintype β] (b : Module.Basis β K G.Aug)

def scalarAugBasis : Module.Basis β L (G.extendField L).Aug :=
  (G.barChange_semilinear L).extendBasis b

theorem scalarAugBasis_apply (i : β) : G.scalarAugBasis L b i = G.scalarAug L (b i) :=
  (G.barChange_semilinear L).extendBasis_apply b i

variable {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (g : (G.extendField L).Point R)

omit [Algebra.FiniteType K A] in
theorem scalarBarLin (x : G.Aug) (a : A) :
    algebraMap L R ((G.extendField L).barLin (G.scalarAug L x) (Scalar.incl K L A a)) =
      algebraMap K R (G.barLin x a) := by
  rw [barLin_apply,G.scalarAug_eval,← IsScalarTower.algebraMap_apply,barLin_apply]

theorem scalarBarTestMatrix (x : G.Aug) (i : β) :
    (G.extendField L).barTestMatrix (G.scalarAugBasis L b) g (G.scalarAug L x) i =
      G.barTestMatrix b (G.restrictPoint L R g) x i := by
  classical
  have hu := (G.extendField L).barTestMatrix_expansion (G.scalarAugBasis L b) g
    (G.scalarAug L x) (Scalar.incl K L A (G.barCoord b i))
  have hv := G.barTestMatrix_expansion b (G.restrictPoint L R g) x (G.barCoord b i)
  have h := G.restrict_adj L g
    (v := (Algebra.ofId K R).toLinearMap.comp (G.barLin x))
    (V := (Algebra.ofId L R).toLinearMap.comp ((G.extendField L).barLin (G.scalarAug L x)))
    (G.scalarBarLin L x) (G.barCoord b i)
  rw [← Scalar.incl_apply,hu,hv] at h
  simp only [G.scalarAugBasis_apply,G.scalarBarLin L] at h
  simpa [barLin_apply,G.evalAug_barCoord,b.repr_self,Module.Basis.coord_apply,Finsupp.single_apply,
    apply_ite] using h

end AffineGroup
end
end CharTwo
