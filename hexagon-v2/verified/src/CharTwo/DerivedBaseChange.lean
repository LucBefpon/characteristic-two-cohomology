import CharTwo.DerivedScalar

/-! # The three base-change squares for the unique formula maps -/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Bar.Resolution
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {J : AffineGroup K B}
    (L : Type) [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist

namespace Reductive
variable (h : G.Reductive)

theorem scalarExt_eval (x : G.FirstExt) :
    (h.extendField L).extEvaluation (G.scalarExt L x) =
      h.scalarConeFirst L (h.extEvaluation x) := by
  obtain ⟨b,rfl⟩ := G.barExt.surjective x
  rw [G.scalarExt_bar,extEvaluation_bar,h.extEvaluation_bar,← G.scalarH_eq_bar L h.smooth,
    h.scalarConeFirst_eval]

theorem scalarExt_symbol (x : G.GrT) :
    (h.extendField L).extSymbol (G.scalarGrT L x) = G.scalarExt L (h.extSymbol x) := by
  rw [extSymbol_apply,h.extSymbol_apply,G.scalarExt_bar,
    h.symbols.base_change L (h.extendField L).symbols,G.scalarH_eq_bar]

theorem tensor_extEvaluation :
    (h.extendField L).extEvaluation.toAlgHom.comp (G.extendExt L).toAlgHom =
      (h.coneFirst_extends L).equiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) h.extEvaluation.toAlgHom) :=
  (G.scalarExt_extends L).square (h.coneFirst_extends L) _ _ (h.scalarExt_eval L)

theorem tensor_extSymbol :
    (h.extendField L).extSymbol.toAlgHom.comp (G.extendGrT L).toAlgHom =
      (G.extendExt L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) h.extSymbol.toAlgHom) :=
  (G.scalarGrT_extends L).square (G.scalarExt_extends L) _ _ (h.scalarExt_symbol L)

end Reductive

/-- The square for each of the three comparisons over any field extension. -/
structure TensorComparisons (h : G.Reductive) (e : G.DerivedMaps h.smooth)
    (d : (G.extendField L).DerivedMaps (h.extendField L).smooth) : Prop where
  cup : d.cup.toAlgHom.comp (G.extendExt L).toAlgHom =
      (h.coneFirst_extends L).equiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) e.cup.toAlgHom)
  tate : d.tate.toAlgHom.comp (G.extendT L).toAlgHom =
      (h.involutionFirst_extends L).equiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) e.tate.toAlgHom)
  symbol : d.symbol.toAlgHom.comp (G.extendGrT L).toAlgHom =
      (G.extendExt L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) e.symbol.toAlgHom)

theorem tensorComparisons (h : G.Reductive) (e : G.DerivedMaps h.smooth)
    (d : (G.extendField L).DerivedMaps (h.extendField L).smooth) :
    TensorComparisons L h e d := by
  rw [h.maps_unique e,(h.extendField L).maps_unique d]
  exact ⟨h.tensor_extEvaluation L,h.tensor_tate L,h.tensor_extSymbol L⟩

end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.extendExt_cycle
#print axioms CharTwo.AffineGroup.extendExt_degree
#print axioms CharTwo.AffineGroup.Hom.extendExt_natural
#print axioms CharTwo.AffineGroup.tensorComparisons
