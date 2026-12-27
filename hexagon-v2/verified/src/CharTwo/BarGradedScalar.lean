import CharTwo.BarGradedPull
import CharTwo.ScalarEquiv
import CharTwo.ScalarGraded

/-! # Extension of fields for the external order sum -/

noncomputable section

open scoped TensorProduct DirectSum

namespace CharTwo.AffineGroup

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]

theorem scalarOrder_mem {i : ℤ} {x : G.T} (hx : x ∈ G.orderAt i) :
    G.scalarT L x ∈ (G.extendField L).orderAt i :=
  Scalar.filtered _ (G.scalarT_F L) i.toNat _ hx

def scalarOrderSum : G.OrderSum →+* (G.extendField L).OrderSum :=
  (G.extendField L).orderSumEquiv.symm.toAlgHom.toRingHom.comp <|
    (G.scalarGrT L).comp G.orderSumEquiv.toAlgHom.toRingHom

theorem scalarOrderSum_graded (z : G.OrderSum) :
    (G.extendField L).orderSumEquiv (G.scalarOrderSum L z) =
      G.scalarGrT L (G.orderSumEquiv z) :=
  (G.extendField L).orderSumEquiv.apply_symm_apply _

theorem scalarOrderSum_extends : Scalar.Extends K L (G.scalarOrderSum L) := by
  apply (G.scalarGrT_extends L).transport G.orderSumEquiv.symm
    (G.extendField L).orderSumEquiv.symm
  intro x
  apply (G.extendField L).orderSumEquiv.injective
  rw [AlgEquiv.apply_symm_apply,G.scalarOrderSum_graded,AlgEquiv.apply_symm_apply]

/-- Expose the module coming from the sum algebra for tensor product typeclass search.
Its scalar action is definitionally the usual direct sum action. -/
instance (priority := 1200) orderSumModule : Module K G.OrderSum := Algebra.toModule

def extendOrderSum : L ⊗[K] G.OrderSum ≃ₐ[L] (G.extendField L).OrderSum :=
  (G.scalarOrderSum_extends L).equiv

theorem extendOrderSum_tmul (c : L) (z : G.OrderSum) :
    G.extendOrderSum L (c ⊗ₜ[K] z) = c • G.scalarOrderSum L z :=
  (G.scalarOrderSum_extends L).equiv_tmul c z

theorem scalarOrderSum_term (i : ℤ) (x : G.T) (hx : x ∈ G.orderAt i) :
    G.scalarOrderSum L (G.orderTerm i x hx) =
      (G.extendField L).orderTerm i (G.scalarT L x) (G.scalarOrder_mem L hx) := by
  by_cases hi : i < 0
  · rw [G.orderTerm_negative hi,(G.extendField L).orderTerm_negative hi,map_zero]
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, i = ↑q := ⟨i.toNat,by omega⟩
  apply (G.extendField L).orderSumEquiv.injective
  rw [G.scalarOrderSum_graded,G.orderSumEquiv_nat q x (G.orderSpace_mem.mp hx),
    scalarGrT,Scalar.graded_term]
  exact ((G.extendField L).orderSumEquiv_nat q _ _).symm

theorem extendOrderSum_term (c : L) (i : ℤ) (x : G.T) (hx : x ∈ G.orderAt i) :
    G.extendOrderSum L (c ⊗ₜ[K] G.orderTerm i x hx) =
      c • (G.extendField L).orderTerm i (G.scalarT L x) (G.scalarOrder_mem L hx) := by
  rw [G.extendOrderSum_tmul,G.scalarOrderSum_term]

theorem scalarOrderSum_degree {i : ℤ} {z : G.OrderSum} (hz : z ∈ G.orderSummand i) :
    G.scalarOrderSum L z ∈ (G.extendField L).orderSummand i := by
  obtain ⟨a,rfl⟩ := hz
  obtain ⟨x,hx,rfl⟩ := G.orderClass_surjective i a
  exact ⟨_,(G.scalarOrderSum_term L i x hx).symm⟩

end CharTwo.AffineGroup
