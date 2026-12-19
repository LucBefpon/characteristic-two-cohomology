import CharTwo.BarNerveGeometry
import CharTwo.BarNerveScalarClasses
import CharTwo.DerivedScalarAction

/-!
# Base change for the regular-function comparison
The squares use the actual conjugation coactions, the multiplicative
self-Ext comparison and both formula maps involving cohomology.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_dist finiteAug

set_option maxHeartbeats 750000

theorem scalarRegularH_ext (x : G.FirstRegularH) :
    (G.extendField L).regularExt (G.scalarRegularH L x) =
      G.scalarExt L (G.regularExt x) := by
  rw [regularExt, regularExt, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    G.scalarRegularH_bar L, G.scalarExt_bar L]

theorem extendRegularH_ext (x : L ⊗[K] G.FirstRegularH) :
    (G.extendField L).regularExt (G.extendRegularH L x) =
      G.extendExt L (Algebra.TensorProduct.map (AlgHom.id L L) G.regularExt.toAlgHom x) :=
  (G.scalarRegularH_extends L).tensor_square_apply (G.scalarExt_extends L)
    G.regularExt.toAlgHom (G.extendField L).regularExt.toAlgHom (G.scalarRegularH_ext L) x

theorem scalarRegularH_part (u : L →ₗ[K] K) (x : (G.extendField L).FirstRegularH) :
    (G.scalarBarH_extends L).part u ((G.extendField L).regularBar x) =
      G.regularBar ((G.scalarRegularH_extends L).part u x) :=
  (G.scalarRegularH_extends L).part_natural (G.scalarBarH_extends L) G.regularBar.toAlgHom
    (G.extendField L).regularBar.toAlgHom (G.scalarRegularH_bar L) u x

theorem scalarRegularH_action (u : L →ₗ[K] K) (v : (G.extendField L).Dual) (x : G.FirstRegularH) :
    (G.scalarRegularH_extends L).part u
      ((G.extendField L).regularAction.rep.action v (G.scalarRegularH L x)) =
        G.regularAction.rep.action (G.lowerDual L u v) x := by
  apply G.regularBar.injective
  rw [← G.scalarRegularH_part L, regularAction_bar, regularAction_bar,
    scalarRegularH_bar, scalarBarH_action]

theorem scalarRegularH_coaction (x : G.FirstRegularH) :
    (G.extendField L).regularAction.ρ (G.scalarRegularH L x) =
      (G.scalarRegularH_extends L).coactionMap A (G.regularAction.ρ x) :=
  (G.scalarRegularH_extends L).coaction_of_part _ _ (G.scalarRegularH_action L) x

theorem scalarRegularH_point {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : (G.extendField L).FirstRegularH →ₐ[L] R) (g : (G.extendField L).Point R) :
    (G.scalarRegularH_extends L).point ((G.extendField L).regularAction.point p g) =
      G.regularAction.point ((G.scalarRegularH_extends L).point p) (G.restrictPoint L R g) :=
  (G.scalarRegularH_extends L).point_of_coaction _ _ (G.scalarRegularH_coaction L) p g

theorem scalarNerve_coact_eval {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (g : (G.extendField L).Point R) (l : List ((G.extendField L).firstGroup.Point R))
    (f : G.FirstCochains) :
    (G.extendField L).nerveEval g l
        ((G.extendField L).nerveRepresentation.coact (G.scalarNerve L f)) =
      G.nerveEval (G.restrictPoint L R g) (l.map (G.firstRestrictPoint L R))
        (G.nerveRepresentation.coact f) := by
  rw [nerveEval_coact, nerveEval_coact, scalarNerve_eval, List.map_map, List.map_map]
  exact congrArg f.eval (List.map_congr_left fun x _ => G.firstRestrictPoint_conjugate L R g x)

namespace Reductive
variable {G} (h : G.Reductive)

theorem scalarRegularH_eval (x : G.FirstRegularH) :
    (h.extendField L).regularEvaluation (G.scalarRegularH L x) =
      h.scalarConeFirst L (h.regularEvaluation x) := by
  rw [regularEvaluation, regularEvaluation, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    G.scalarRegularH_ext L, h.scalarExt_eval L]

theorem scalarRegularH_symbol (x : G.GrT) :
    (h.extendField L).regularSymbol (G.scalarGrT L x) = G.scalarRegularH L (h.regularSymbol x) := by
  apply (G.extendField L).regularExt.injective
  rw [regularSymbol_apply, G.scalarRegularH_ext L, regularSymbol_apply, h.scalarExt_symbol L]

theorem tensor_regularEvaluation :
    (h.extendField L).regularEvaluation.toAlgHom.comp (G.extendRegularH L).toAlgHom =
      (h.coneFirst_extends L).equiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) h.regularEvaluation.toAlgHom) :=
  (G.scalarRegularH_extends L).square (h.coneFirst_extends L) _ _ (h.scalarRegularH_eval L)

theorem tensor_regularSymbol :
    (h.extendField L).regularSymbol.toAlgHom.comp (G.extendGrT L).toAlgHom =
      (G.extendRegularH L).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) h.regularSymbol.toAlgHom) :=
  (G.scalarGrT_extends L).square (G.scalarRegularH_extends L) _ _ (h.scalarRegularH_symbol L)

end Reductive


end
end CharTwo.AffineGroup
