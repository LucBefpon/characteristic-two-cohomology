import CharTwo.ActionSubquotient
import CharTwo.TateInvariant

/-!
# Rational conjugation on the Tate quotient

The fixed functions and transfers are stable under the entire comodule,
so this construction retains the action over arbitrary test algebras,
including over finite and imperfect ground fields.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
open Frontier.Tate (fixedRing)
open CharTwo.Symbol
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

theorem inversion_equivariant : G.conjugation.Equivariant G.conjugation G.σ := by
  intro R _ _ p g
  rw [conjugation_point, conjugation_point]
  change ((g⁻¹ * (⟨p⟩ : G.Point R) * g)⁻¹).eval = (g⁻¹ * (⟨p⟩ : G.Point R)⁻¹ * g).eval
  rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

theorem conjugation_sigma (u : G.Dual) (a : A) :
    G.conjugation.rep.action u (G.σ a) = G.σ (G.conjugation.rep.action u a) :=
  AlgebraAction.Equivariant.on_rep G.inversion_equivariant u a

theorem fixed_action_exists : ∃ X : G.AlgebraAction (fixedRing G.σ.toRingHom),
    X.Equivariant G.conjugation (Inversion.fixedIncl G.σ) := by
  apply AlgebraAction.exists_of_injective _ _ (fun _ _ h => Subtype.ext h)
  intro u a
  have he : G.σ (G.conjugation.rep.action u a.val) = G.conjugation.rep.action u a.val := by
    rw [← conjugation_sigma, show G.σ a.val = a.val from a.property]
  exact ⟨⟨_, he⟩, rfl⟩

def fixedAction : G.AlgebraAction (fixedRing G.σ.toRingHom) := G.fixed_action_exists.choose

theorem fixed_action_equivariant :
    G.fixedAction.Equivariant G.conjugation (Inversion.fixedIncl G.σ) :=
  G.fixed_action_exists.choose_spec

theorem fixed_action_val (u : G.Dual) (a : fixedRing G.σ.toRingHom) :
    (G.fixedAction.rep.action u a).val = G.conjugation.rep.action u a.val :=
  (AlgebraAction.Equivariant.on_rep G.fixed_action_equivariant _ _).symm

theorem tate_action_exists : ∃ X : G.AlgebraAction G.T,
    G.fixedAction.Equivariant X (clsAlg K G.σ.toRingHom) := by
  apply AlgebraAction.exists_of_surjective _ _ (cls_surjective _)
  intro u a ha
  obtain ⟨b, hb⟩ := (cls_eq_zero_iff a).mp ha
  apply (cls_eq_zero_iff _).mpr
  refine ⟨G.conjugation.rep.action u b, ?_⟩
  change b + G.σ b = a.val at hb
  rw [fixed_action_val, ← hb, map_add, G.conjugation_sigma]
  rfl

def tateAction : G.AlgebraAction G.T := G.tate_action_exists.choose

theorem tate_action_equivariant :
    G.fixedAction.Equivariant G.tateAction (clsAlg K G.σ.toRingHom) :=
  G.tate_action_exists.choose_spec

theorem tate_action_cls (u : G.Dual) (a : fixedRing G.σ.toRingHom) :
    G.tateAction.rep.action u (cls _ a) = cls _ (G.fixedAction.rep.action u a) :=
  AlgebraAction.Equivariant.on_rep G.tate_action_equivariant _ _

theorem tate_act (g : G.Point K) : G.tateAction.act g = actT g := by
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := cls_surjective _ b
  rw [AlgebraAction.act_apply, G.tate_action_cls]
  change cls _ _ = mapTate (conjugate g).pull.toRingHom (conjugate g).inv a
  rw [mapTate_cls]
  apply congrArg (cls _)
  apply Subtype.ext
  rw [fixed_action_val, ← AlgebraAction.act_apply, conjugation_act]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)

theorem evalT_rational : G.tateAction.Equivariant (G.involutionAction s) G.evalT := by
  apply AlgebraAction.equivariant_action.mpr
  intro u b
  obtain ⟨a, rfl⟩ := cls_surjective _ b
  rw [tate_action_cls, evalT, Inversion.eval_cls, Inversion.eval_cls,
    AlgebraAction.Equivariant.on_rep (G.involution_equivariant s), fixed_action_val]

end
end CharTwo.AffineGroup
