import CharTwo.BarNerveAction
import CharTwo.VertexGradedRational

/-!
# Subrepresentations and the quotient map of regular cocycles
The inclusions and retractions of normalized cochains and the passage
from full cocycles to classes are morphisms of rational representations.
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

open Bar.FiniteGroup

theorem nerveBarRep_exists :
    ∃ Y : G.Representation (Bar.Cochain K G.Aug),
      Y.Intertwines G.nerveRepresentation (realizeBar G.firstGroup).toLinearMap := by
  refine G.nerveRepresentation.induce _ (realizeBar_injective G.firstGroup) ?_
  intro u f
  refine ⟨distributions G.firstGroup (G.nerveRepresentation.action u (realizeBar G.firstGroup f)), ?_⟩
  exact (G.nerveRepresentation_projector u (realizeBar G.firstGroup f)).symm.trans
    (by rw [distributions_realize]; rfl)

def nerveBarRep : G.Representation (Bar.Cochain K G.Aug) := G.nerveBarRep_exists.choose

theorem nerveBarRep_intertwines :
    G.nerveBarRep.Intertwines G.nerveRepresentation (realizeBar G.firstGroup).toLinearMap :=
  G.nerveBarRep_exists.choose_spec

theorem nerveBarRep_action (u : G.Dual) (z : Bar.Cochain K G.Aug) :
    G.nerveRepresentation.action u (realizeBar G.firstGroup z) =
      realizeBar G.firstGroup (G.nerveBarRep.action u z) :=
  (intertwines_all _ _ _).mp G.nerveBarRep_intertwines u z

theorem nerveBarRep_test {β : Type} [Fintype β] (b : Module.Basis β K G.Aug)
    (g : G.Point R) (u : R →ₗ[K] K) (z : Bar.Cochain K G.Aug) :
    G.nerveBarRep.action (Dual.ofLin G (u.comp g.eval.toLinearMap)) z =
      Bar.Relative.pull b (G.barTestMatrix b g) u z := by
  apply realizeBar_injective G.firstGroup
  rw [← nerveBarRep_action, nerveRepresentation_bar_test G b]

theorem nerveBarRep_retract :
    G.nerveRepresentation.Intertwines G.nerveBarRep (distributions G.firstGroup).toLinearMap := by
  apply (intertwines_all _ _ _).mpr
  intro u x
  apply realizeBar_injective G.firstGroup
  exact (G.nerveBarRep_action u _).symm.trans (G.nerveRepresentation_projector u x)

theorem nerveBarRep_d :
    G.nerveBarRep.Intertwines G.nerveBarRep (Bar.d K G.Aug) := by
  apply (intertwines_all _ _ _).mpr
  intro u f
  apply realizeBar_injective G.firstGroup
  rw [← nerveBarRep_action, realizeBar_d, realizeBar_d, ← nerveBarRep_action]
  exact G.nerveRepresentation_d _ _

theorem nerveHom_intertwines :
    G.nerveRepresentation.Intertwines G.nerveRepresentation (regularHom G.firstGroup) :=
  (intertwines_all _ _ _).mpr G.nerveRepresentation_hom

theorem nerveCyclesRep_exists :
    ∃ Y : G.Representation G.FirstCocycles,
      Y.Intertwines G.nerveRepresentation G.FirstCocycles.val.toLinearMap := by
  apply G.nerveRepresentation.induce _ Subtype.val_injective
  exact fun u z => ⟨G.nerveCycle u z,rfl⟩

def nerveCyclesRep : G.Representation G.FirstCocycles := G.nerveCyclesRep_exists.choose

theorem nerveCyclesRep_inclusion :
    G.nerveCyclesRep.Intertwines G.nerveRepresentation G.FirstCocycles.val.toLinearMap :=
  G.nerveCyclesRep_exists.choose_spec

theorem nerveCyclesRep_action (u : G.Dual) (z : G.FirstCocycles) :
    G.nerveCyclesRep.action u z = G.nerveCycle u z :=
  Subtype.ext ((intertwines_all _ _ _).mp G.nerveCyclesRep_inclusion u z).symm

theorem nerveCyclesRep_quotient :
    G.nerveCyclesRep.Intertwines G.regularAction.rep G.firstClass.toLinearMap := by
  apply (intertwines_all _ _ _).mpr
  intro u z
  rw [nerveCyclesRep_action]
  exact G.regularAction_class _ _


end
end CharTwo.AffineGroup
