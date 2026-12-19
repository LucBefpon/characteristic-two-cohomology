import CharTwo.AdjointChain
import CharTwo.CupInvariant
import CharTwo.TateFactor

/-!
# Rational action on the cup algebra and its Frobenius factorization

The coaction on polynomial cochains preserves cycles and boundaries.
Transport along the natural multiplicative comparison gives an action on
normalized bar cohomology. It agrees on K-points with the previously
constructed restriction maps. The Cartan homotopy kills the Lie action on
the source algebra itself, before restriction to the reduced cone.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A)

theorem cycle_action_exists : ∃ X : G.AlgebraAction G.polyD.cycles,
    X.Equivariant G.adjoint G.polyD.cycles.val := by
  apply AlgebraAction.exists_of_injective _ _ (fun _ _ h => Subtype.ext h)
  intro u a
  have he : G.polyD.d (G.adjoint.rep.action u a.val) = 0 := by
    rw [← adjoint_action_d, Differential.d_cycle, map_zero]
  exact ⟨⟨_, he⟩, rfl⟩

def cycleAction : G.AlgebraAction G.polyD.cycles := G.cycle_action_exists.choose

theorem cycle_equivariant : G.cycleAction.Equivariant G.adjoint G.polyD.cycles.val :=
  G.cycle_action_exists.choose_spec

theorem cycle_action_val (u : G.Dual) (a : G.polyD.cycles) :
    (G.cycleAction.rep.action u a).val = G.adjoint.rep.action u a.val :=
  (AlgebraAction.Equivariant.on_rep G.cycle_equivariant u a).symm

/-- The cup class of a polynomial cocycle. -/
def cupClass : G.polyD.cycles →ₐ[K] G.H :=
  G.comparison.symm.toAlgHom.comp G.polyD.cls

theorem cupClass_compare (a : G.polyD.cycles) :
    G.comparison (G.cupClass a) = G.polyD.cls a := G.comparison.apply_symm_apply _

theorem cupClass_surjective : Function.Surjective G.cupClass :=
  G.comparison.symm.surjective.comp G.polyD.cls_surjective

theorem cupClass_zero (a : G.polyD.cycles) : G.cupClass a = 0 ↔ ∃ p, G.polyD.d p = a.val := by
  rw [← G.polyD.cls_eq_zero_iff, ← cupClass_compare]
  exact (map_eq_zero_iff _ G.comparison.injective).symm

theorem evalH_cupClass (a : G.polyD.cycles) :
    G.evalH (G.cupClass a) = G.polyD.restrict a.val := by
  rw [evalH_compare, cupClass_compare, Differential.eval_cls]

theorem cup_action_exists : ∃ X : G.AlgebraAction G.H,
    G.cycleAction.Equivariant X G.cupClass := by
  apply AlgebraAction.exists_of_surjective _ _ G.cupClass_surjective
  intro u z hz
  obtain ⟨p, hp⟩ := (G.cupClass_zero z).mp hz
  rw [G.cupClass_zero, cycle_action_val, ← hp, adjoint_action_d]
  exact ⟨_, rfl⟩

def cupAction : G.AlgebraAction G.H := G.cup_action_exists.choose

theorem cup_equivariant : G.cycleAction.Equivariant G.cupAction G.cupClass :=
  G.cup_action_exists.choose_spec

theorem cup_action_cls (u : G.Dual) (a : G.polyD.cycles) :
    G.cupAction.rep.action u (G.cupClass a) = G.cupClass (G.cycleAction.rep.action u a) :=
  AlgebraAction.Equivariant.on_rep G.cup_equivariant u a

theorem cup_act (g : G.Point K) : G.cupAction.act g = actH g := by
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := G.cupClass_surjective b
  apply G.comparison.injective
  rw [AlgebraAction.Equivariant.on_act G.cup_equivariant, actH, Hom.comparison_natural,
    cupClass_compare, cupClass_compare, Differential.map_cls]
  apply congrArg G.polyD.cls
  apply Subtype.ext
  exact (AlgebraAction.Equivariant.on_act G.cycle_equivariant g a).symm.trans
    (DFunLike.congr_fun (G.adjoint_act g) _)

theorem evalH_rational (s : G.Smooth) : G.cupAction.Equivariant (G.coneAction s) G.evalH := by
  apply AlgebraAction.equivariant_action.mpr
  intro u b
  obtain ⟨a, rfl⟩ := G.cupClass_surjective b
  rw [cup_action_cls, evalH_cupClass, evalH_cupClass,
    AlgebraAction.Equivariant.on_rep (G.cone_equivariant s), cycle_action_val]

theorem cup_deriv_zero (v : G.lie) (b : G.H) : G.cupAction.deriv v b = 0 := by
  obtain ⟨a, rfl⟩ := G.cupClass_surjective b
  change G.cupAction.rep.action v.val _ = 0
  rw [cup_action_cls, cupClass_zero, cycle_action_val]
  exact ⟨_, (G.infinitesimal_boundary v a).symm⟩

theorem cup_first_fixed (b : G.H) : Representation.FirstFixed G.cupAction.rep b :=
  (Representation.fixed_iff_lie _ _).mpr (fun v => G.cup_deriv_zero v b)

theorem cup_factors (s : G.Smooth) : Representation.FactorsFrobenius G.cupAction.rep :=
  (Representation.factors_iff_first _ s).mpr G.cup_first_fixed

end
end CharTwo.AffineGroup
