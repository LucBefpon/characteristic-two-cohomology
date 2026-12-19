import CharTwo.BarGradedScalar
import CharTwo.BarGradedTensor

/-! # Tensor extension of every order quotient, including nonpositive orders -/

noncomputable section

open scoped TensorProduct DirectSum

namespace CharTwo.AffineGroup

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]

theorem extendOrderSum_preserves :
    SumExtension.Preserves (V := G.orderQuotient) (W := (G.extendField L).orderQuotient)
      (G.extendOrderSum L).toLinearEquiv := by
  intro i x
  obtain ⟨x,hx,rfl⟩ := G.orderClass_surjective i x
  refine ⟨(G.extendField L).orderClass i (G.scalarT L x) (G.scalarOrder_mem L hx),?_⟩
  change G.extendOrderSum L ((1:L) ⊗ₜ[K] G.orderTerm i x hx) =
    (G.extendField L).orderTerm i (G.scalarT L x) (G.scalarOrder_mem L hx)
  rw [G.extendOrderSum_term,one_smul]

theorem extendOrderSum_degree (i : ℤ) :
    ((G.orderSummand i).baseChange L).map (G.extendOrderSum L).toLinearMap =
      (G.extendField L).orderSummand i :=
  SumExtension.map_range _ (G.extendOrderSum_preserves L) i

def extendOrderQuotient (i : ℤ) :
    L ⊗[K] G.orderQuotient i ≃ₗ[L] (G.extendField L).orderQuotient i :=
  SumExtension.equiv _ (G.extendOrderSum_preserves L) i

theorem extendOrderQuotient_insert (i : ℤ) (x : L ⊗[K] G.orderQuotient i) :
    DirectSum.lof L ℤ (G.extendField L).orderQuotient i (G.extendOrderQuotient L i x) =
      G.extendOrderSum L ((DirectSum.lof K ℤ G.orderQuotient i).baseChange L x) :=
  SumExtension.insert_piece _ (G.extendOrderSum_preserves L) i x

theorem extendOrderQuotient_project (i : ℤ) (z : L ⊗[K] G.OrderSum) :
    G.extendOrderQuotient L i ((DirectSum.component K ℤ G.orderQuotient i).baseChange L z) =
      DirectSum.component L ℤ (G.extendField L).orderQuotient i (G.extendOrderSum L z) :=
  SumExtension.project_piece _ (G.extendOrderSum_preserves L) i z

theorem extendOrderQuotient_class (c : L) (i : ℤ) (x : G.T) (hx : x ∈ G.orderAt i) :
    G.extendOrderQuotient L i (c ⊗ₜ[K] G.orderClass i x hx) =
      c • (G.extendField L).orderClass i (G.scalarT L x) (G.scalarOrder_mem L hx) := by
  have hi : Function.Injective (DirectSum.lof L ℤ (G.extendField L).orderQuotient i) :=
    Function.LeftInverse.injective (SumExtension.project_insert (K := L)
      (V := (G.extendField L).orderQuotient) i)
  apply hi
  rw [G.extendOrderQuotient_insert,LinearMap.baseChange_tmul,map_smul]
  exact G.extendOrderSum_term L c i x hx

end CharTwo.AffineGroup
