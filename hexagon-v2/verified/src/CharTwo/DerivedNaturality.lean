import CharTwo.DerivedEvaluation

/-!
# Equivariance and naturality for the three actual algebra maps

All equivalences are equivariant in both directions over arbitrary
test algebras. The diagrams below range over arbitrary homomorphisms
of reductive groups over the field. In the cohomology entries these
use the map on the endomorphisms of the injective resolutions.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup Symbol Frontier.Tate

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {J : AffineGroup K B}


namespace AffineGroup

/-- Equivariance of both homomorphisms of a rational algebra isomorphism. -/
structure RationalIso (X : G.AlgebraAction B) (Y : G.AlgebraAction C) (e : B ≃ₐ[K] C) :
    Prop where
  forward : X.Equivariant Y e.toAlgHom
  backward : Y.Equivariant X e.symm.toAlgHom

theorem rationalIso_of_equivariant {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {e : B ≃ₐ[K] C} (h : X.Equivariant Y e.toAlgHom) : RationalIso X Y e :=
  ⟨h,h.reverse⟩

namespace Reductive
variable [CharP K 2] [Algebra.FiniteType K A] (h : G.Reductive)

theorem extEvaluation_rational :
    ∃ Y : G.AlgebraAction (G.coneAction h.smooth).firstInvariants,
      Y.Equivariant (G.coneAction h.smooth) (G.coneAction h.smooth).firstInvariants.val ∧
        RationalIso G.extAction Y h.extEvaluation := by
  obtain ⟨Y,hY,he⟩ := ((theoremAFields K).at_group G h).cohomology.rational
  refine ⟨Y,hY,rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_)⟩
  intro u x
  obtain ⟨b,rfl⟩ := G.barExt.surjective x
  change Y.rep.action u (h.extEvaluation (G.barExt b)) = h.extEvaluation _
  rw [extEvaluation_bar,G.ext_action,extEvaluation_bar]
  exact AlgebraAction.Equivariant.on_rep he u b

theorem tateEvaluation_rational :
    ∃ Y : G.AlgebraAction (G.involutionAction h.smooth).firstInvariants,
      Y.Equivariant (G.involutionAction h.smooth) (G.involutionAction h.smooth).firstInvariants.val ∧
        RationalIso G.tateAction Y h.tateEvaluation := by
  obtain ⟨Y,hY,he⟩ := ((theoremAFields K).at_group G h).tate.rational
  exact ⟨Y,hY,rationalIso_of_equivariant he⟩

theorem extSymbol_rational : ∃ X : G.AlgebraAction G.GrT,
    G.InducedGrAction X ∧ RationalIso X G.extAction h.extSymbol := by
  obtain ⟨X,hX,he⟩ := h.symbols.rational
  refine ⟨X,hX,rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_)⟩
  intro u x
  change G.extAction.rep.action u (h.extSymbol x) = h.extSymbol _
  rw [extSymbol_apply,extSymbol_apply,G.ext_action]
  exact congrArg G.barExt (AlgebraAction.Equivariant.on_rep he u x)

variable [Algebra.FiniteType K B] (k : J.Reductive) (f : G.Hom J)

theorem extEvaluation_natural (x : J.FirstExt) :
    h.extEvaluation (f.pullExt x) = f.pullNFirst h.smooth k.smooth (k.extEvaluation x) := by
  obtain ⟨b,rfl⟩ := J.barExt.surjective x
  rw [f.pullExt_barExt,h.extEvaluation_bar,k.extEvaluation_bar]
  exact f.evalHFirst_natural h.smooth k.smooth b

theorem tateEvaluation_natural (x : J.T) :
    h.tateEvaluation (f.pullT x) = f.pullIFirst h.smooth k.smooth (k.tateEvaluation x) :=
  f.evalTFirst_natural h.smooth k.smooth x

theorem extSymbol_natural (x : J.GrT) :
    h.extSymbol (f.pullGrT x) = f.pullExt (k.extSymbol x) := by
  rw [h.extSymbol_apply,k.extSymbol_apply,f.pullExt_barExt,h.symbols.natural k.symbols]

end Reductive
end AffineGroup
end
end CharTwo
