import CharTwo.BarGradedOrderAction
import CharTwo.BarGradedOrderZero
import CharTwo.DerivedQuotient

/-!
# The symbol isomorphism on the literal direct sum, with target self-Ext

Each fixed representative maps to the class of its initial polynomial.
The characterization specifies an algebra isomorphism including degree zero.
-/

noncomputable section

open scoped DirectSum
open CharTwo.Symbol Frontier.Tate

namespace CharTwo.AffineGroup.Reductive

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (h : G.Reductive)

def orderSumSymbol : G.OrderSum ≃ₐ[K] G.FirstExt :=
  G.orderSumEquiv.trans h.extSymbol

theorem orderSumSymbol_apply (z : G.OrderSum) :
    h.orderSumSymbol z = h.extSymbol (G.orderSumEquiv z) := rfl

theorem orderSumSymbol_of (q : ℕ) (x : G.orderQuotient q) :
    h.orderSumSymbol (DirectSum.of G.orderQuotient q x) = (h.orderExt q x).val :=
  congrArg h.extSymbol (G.orderSumEquiv_of q x)

theorem orderSumSymbol_degree (q : ℕ) (z : G.OrderSum) :
    h.orderSumSymbol z ∈ G.FirstExtq q ↔ z ∈ G.orderSummand q := by
  rw [h.orderSumSymbol_apply,h.extSymbol_degree,G.orderSumEquiv_grade]

theorem orderSumSymbol_formula (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.extComparison (h.orderSumSymbol (G.orderTerm q (Symbol.cls G.σ.toRingHom a)
      (G.orderSpace_mem.mpr (cls_mem_F ha)))) = G.polyD.cls (G.initialCycle h.smooth a ha) := by
  rw [h.orderSumSymbol_apply,G.orderSumEquiv_nat q _ (cls_mem_F ha),h.extSymbol_formula]

theorem orderSumSymbol_constant (x : G.T) (hx : x ∈ G.orderAt 0) :
    h.orderSumSymbol (G.orderTerm 0 x hx) = algebraMap K G.FirstExt (G.tateCounit x) := by
  rw [G.orderTerm_zero_formula,AlgEquiv.commutes]

theorem orderSumSymbol_unique (e : G.OrderSum ≃ₐ[K] G.FirstExt)
    (he : ∀ (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
      G.extComparison (e (G.orderTerm q (Symbol.cls G.σ.toRingHom a)
        (G.orderSpace_mem.mpr (cls_mem_F ha)))) = G.polyD.cls (G.initialCycle h.smooth a ha)) :
    e = h.orderSumSymbol := by
  apply AlgEquiv.ext
  intro z
  induction z using G.orderSum_induction with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | hom q x hx =>
    obtain ⟨a,ha,rfl⟩ := mem_F.mp hx
    exact G.extComparison.injective ((he q a ha).trans (h.orderSumSymbol_formula q a ha).symm)

theorem orderSumSymbol_equivariant {Y : G.AlgebraAction G.OrderSum} (hY : G.OrderInduced Y) :
    RationalIso Y G.extAction h.orderSumSymbol := by
  obtain ⟨X,hX,hE⟩ := h.extSymbol_rational
  exact rationalIso_of_equivariant (AlgebraAction.Equivariant.chain
    ((orderInduced_iff hX).mp hY) hE.forward)

theorem orderSumSymbol_rational :
    ∃ (X : G.AlgebraAction G.GrT) (Y : G.AlgebraAction G.OrderSum),
      G.InducedGrAction X ∧ G.OrderInduced Y ∧
      RationalIso Y X G.orderSumEquiv ∧ RationalIso Y G.extAction h.orderSumSymbol ∧
      Representation.TestMap Y.rep G.extAction.rep h.orderSumSymbol.toLinearMap ∧
      Representation.TestMap G.extAction.rep Y.rep h.orderSumSymbol.symm.toLinearMap ∧
      Representation.QuotientAction G.orderQuotient Y.rep G.tateAction.rep G.orderSpace
        (fun i => (G.higherOrder i).mkQ) := by
  obtain ⟨X,hX,_⟩ := h.extSymbol_rational
  let Y := X.alongEquiv G.orderSumEquiv
  have hY : G.OrderInduced Y := hX.direct
  have hE := h.orderSumSymbol_equivariant hY
  have ht := AlgebraAction.Equivariant.testBoth hE.forward
  exact ⟨X,Y,hX,hY,rationalIso_of_equivariant (X.alongEquiv_equivariant _),hE,
    ht.1,ht.2,hY.quotients⟩

variable [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {H : AffineGroup K B} (k : H.Reductive) (f : G.Hom H)

theorem orderSumSymbol_natural (z : H.OrderSum) :
    h.orderSumSymbol (f.pullOrderSum z) = f.pullExt (k.orderSumSymbol z) := by
  rw [h.orderSumSymbol_apply,k.orderSumSymbol_apply,f.orderSum_natural,h.extSymbol_natural k f]

theorem orderExt_natural (q : ℕ) (x : H.orderQuotient q) :
    (h.orderExt q (f.pullOrderQuotient q x)).val = f.pullExt (k.orderExt q x).val := by
  rw [← h.orderSumSymbol_of,← k.orderSumSymbol_of,← f.pullOrderSum_of,h.orderSumSymbol_natural k]

end CharTwo.AffineGroup.Reductive
