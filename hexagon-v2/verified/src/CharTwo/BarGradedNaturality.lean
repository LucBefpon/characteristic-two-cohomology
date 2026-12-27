import CharTwo.BarGradedExt
import CharTwo.BarGradedCoordinates
import CharTwo.BarGradedOrderTensor
import CharTwo.BarFunctorAction

/-!
# Field extension, pullback, coaction and the direct order symbol

The scalar and pullback diagrams concern the same coefficientwise maps.
-/

noncomputable section

open scoped TensorProduct DirectSum

namespace CharTwo.AffineGroup

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {J : AffineGroup K B} (L : Type) [Field L] [Algebra K L]

theorem extendOrderSum_graded (G : AffineGroup K A) :
    (G.extendField L).orderSumEquiv.toAlgHom.comp (G.extendOrderSum L).toAlgHom =
      (G.extendGrT L).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) G.orderSumEquiv.toAlgHom) :=
  (G.scalarOrderSum_extends L).square (G.scalarGrT_extends L) _ _ (G.scalarOrderSum_graded L)

namespace Hom

variable (f : G.Hom J)

theorem pullOrderSum_scalar (z : J.OrderSum) :
    (f.scalarExtension L).pullOrderSum (J.scalarOrderSum L z) =
      G.scalarOrderSum L (f.pullOrderSum z) := by
  apply (G.extendField L).orderSumEquiv.injective
  rw [orderSum_natural,J.scalarOrderSum_graded,G.scalarOrderSum_graded,f.orderSum_natural,
    BarFunctor.pullGrT_scalar]

theorem pullOrderSum_tensor :
    (f.scalarExtension L).pullOrderSum.comp (J.extendOrderSum L).toAlgHom =
      (G.extendOrderSum L).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) f.pullOrderSum) :=
  (J.scalarOrderSum_extends L).square (G.scalarOrderSum_extends L) _ _ (f.pullOrderSum_scalar L)

set_option maxHeartbeats 560000 in
theorem pullOrderQuotient_tensor (i : ℤ) (x : L ⊗[K] J.orderQuotient i) :
    (f.scalarExtension L).pullOrderQuotient i (J.extendOrderQuotient L i x) =
      G.extendOrderQuotient L i ((f.pullOrderQuotient i).baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x =>
    obtain ⟨x,hx,rfl⟩ := J.orderClass_surjective i x
    rw [LinearMap.baseChange_tmul,J.extendOrderQuotient_class L c i x hx,
      map_smul,f.pullOrderQuotient_class i x hx,
      G.extendOrderQuotient_class L c i (f.pullT x) (f.pull_orderAt hx),
      (f.scalarExtension L).pullOrderQuotient_class i _ (J.scalarOrder_mem L hx)]
    apply congrArg (c • ·)
    exact congrArg (fun a : (G.extendField L).orderSpace i =>
      ((G.extendField L).higherOrder i).mkQ a) (Subtype.ext (BarFunctor.pullT_scalar f L x))

end Hom

variable [CharP K 2] [Algebra.FiniteType K A] (h : G.Reductive)

namespace Reductive

variable [CharP L 2]

theorem orderSumSymbol_scalar (z : G.OrderSum) :
    (h.extendField L).orderSumSymbol (G.scalarOrderSum L z) = G.scalarExt L (h.orderSumSymbol z) := by
  exact (congrArg (h.extendField L).extSymbol (G.scalarOrderSum_graded L z)).trans
    (h.scalarExt_symbol L (G.orderSumEquiv z))

theorem orderSumSymbol_tensor :
    (h.extendField L).orderSumSymbol.toAlgHom.comp (G.extendOrderSum L).toAlgHom =
      (G.extendExt L).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) h.orderSumSymbol.toAlgHom) :=
  (G.scalarOrderSum_extends L).square (G.scalarExt_extends L) _ _ (h.orderSumSymbol_scalar L)

include h in
theorem orderSum_coaction {X : G.AlgebraAction G.OrderSum}
    {Y : (G.extendField L).AlgebraAction (G.extendField L).OrderSum}
    (hX : G.OrderInduced X) (hY : (G.extendField L).OrderInduced Y) (z : G.OrderSum) :
    Y.ρ (G.scalarOrderSum L z) = (G.scalarOrderSum_extends L).coactionMap A (X.ρ z) :=
  BarFunctor.reflect L (G.scalarOrderSum_extends L) (G.scalarExt_extends L)
    h.orderSumSymbol (h.extendField L).orderSumSymbol (h.orderSumSymbol_scalar L)
    (h.orderSumSymbol_equivariant hX).forward ((h.extendField L).orderSumSymbol_equivariant hY).forward
    (G.scalarExt_coaction L) z

end Reductive

variable [Algebra.FiniteType K B] (k : J.Reductive)

theorem Isomorphism.orderSum_symbol (i : G.Isomorphism J) (z : J.OrderSum) :
    h.orderSumSymbol (i.orderSum z) = i.cohomology (k.orderSumSymbol z) :=
  h.orderSumSymbol_natural k i.hom z

end CharTwo.AffineGroup
