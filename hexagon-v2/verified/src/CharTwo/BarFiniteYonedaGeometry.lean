import CharTwo.BarFiniteYonedaSymbols
import CharTwo.ManuscriptA

/-!
# Evaluation and symbols in the finite rational Yoneda algebra

The small copy of the finite quotient carries the full evaluation
and symbol equivalences. Their formulas concern the individual
sequence classes, with the same grading, rational conjugation and
restriction as the derived version of Theorem A.
-/

namespace CharTwo.AffineGroup
open Bar.Yoneda.Rational Bar.Yoneda.Rational.Extension
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    (G : AffineGroup K A) {p q : ℕ}
attribute [local instance] finite_first finite_dist


open Symbol Frontier.Tate

namespace Reductive
variable {G} (h : G.Reductive)

def finiteYonedaEvaluation : G.SmallYoneda ≃ₐ[K] (G.coneAction h.smooth).firstInvariants :=
  G.smallYonedaDerived.trans h.extEvaluation

def finiteYonedaSymbol : G.GrT ≃ₐ[K] G.SmallYoneda :=
  h.extSymbol.trans G.smallYonedaDerived.symm

theorem finiteYonedaEvaluation_poly (x : G.SmallYoneda) :
    (h.finiteYonedaEvaluation x).val = G.polyD.eval (G.extComparison (G.smallYonedaDerived x)) :=
  h.extEvaluation_poly _

theorem finiteYonedaEvaluation_degree (q : ℕ) (x : G.SmallYoneda) :
    (h.finiteYonedaEvaluation x).val ∈ G.coneDegree q ↔ x ∈ G.smallYonedaGrade q :=
  (h.extEvaluation_degree q _).trans (G.smallYonedaDerived_degree q x)

theorem finiteYonedaEvaluation_sequence {x : G.FiniteSequence q}
    {a : fixedRing G.σ.toRingHom} {ha : a.val ∈ G.m ^ q}
    (hx : G.FiniteExtensionSymbol h.smooth x a ha) :
    (h.finiteYonedaEvaluation (G.sequenceClass x)).val = G.polyD.restrict (G.initial h.smooth a.val ha) := by
  rw [h.finiteYonedaEvaluation_poly,show G.extComparison (G.smallYonedaDerived (G.sequenceClass x)) =
    G.polyD.cls (G.initialCycle h.smooth a ha) from hx,Differential.eval_cls]
  rfl

theorem finiteYonedaSymbol_apply (x : G.GrT) :
    G.smallYonedaDerived (h.finiteYonedaSymbol x) = h.extSymbol x :=
  G.smallYonedaDerived.apply_symm_apply _

theorem finiteYonedaSymbol_degree (q : ℕ) (x : G.GrT) :
    h.finiteYonedaSymbol x ∈ G.smallYonedaGrade q ↔ x ∈ grade K G.F q := by
  rw [← G.smallYonedaDerived_degree,h.finiteYonedaSymbol_apply,h.extSymbol_degree]

theorem finiteYonedaSymbol_formula (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.extComparison (G.smallYonedaDerived (h.finiteYonedaSymbol (G.fixedSymbol a ha))) =
      G.polyD.cls (G.initialCycle h.smooth a ha) :=
  (congrArg G.extComparison (h.finiteYonedaSymbol_apply _)).trans (h.extSymbol_formula q a ha)

theorem finiteYonedaSymbol_sequence (x : G.FiniteSequence q)
    (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.FiniteExtensionSymbol h.smooth x a ha ↔
      G.sequenceClass x = h.finiteYonedaSymbol (G.fixedSymbol a ha) :=
  (finiteExtension_iff (h := h) x a ha).trans
    ((congrArg (G.smallYonedaDerived (G.sequenceClass x) = ·)
      (h.finiteYonedaSymbol_apply _).symm).to_iff.trans G.smallYonedaDerived.injective.eq_iff)

theorem finiteYonedaEvaluation_rational :
    ∃ Y : G.AlgebraAction (G.coneAction h.smooth).firstInvariants,
      Y.Equivariant (G.coneAction h.smooth) (G.coneAction h.smooth).firstInvariants.val ∧
        RationalIso G.finiteYonedaAction Y h.finiteYonedaEvaluation := by
  obtain ⟨Y,hY,he⟩ := h.extEvaluation_rational
  refine ⟨Y,hY,rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_)⟩
  intro u x
  exact (AlgebraAction.Equivariant.on_rep he.forward u (G.smallYonedaDerived x)).trans
    (congrArg h.extEvaluation (G.finiteYonedaAction_rep u x).symm)

theorem finiteYonedaSymbol_rational :
    ∃ X : G.AlgebraAction G.GrT, G.InducedGrAction X ∧ RationalIso X G.finiteYonedaAction h.finiteYonedaSymbol := by
  obtain ⟨X,hX,he⟩ := h.extSymbol_rational
  refine ⟨X,hX,rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_)⟩
  intro u x
  exact (AlgebraAction.Equivariant.on_rep G.finiteYonedaAction_rational.backward u (h.extSymbol x)).trans
    (congrArg G.smallYonedaDerived.symm (AlgebraAction.Equivariant.on_rep he.forward u x))

include h in
theorem finiteYoneda_ring : NormalGorensteinDomain K G.SmallYoneda :=
  (h.ext_ring.transfer G.smallYonedaDerived.symm).localized

variable {H : AffineGroup K B} (k : H.Reductive) (f : G.Hom H)

theorem finiteYonedaEvaluation_natural (x : H.SmallYoneda) :
    h.finiteYonedaEvaluation (f.pullSmallYoneda x) =
      f.pullNFirst h.smooth k.smooth (k.finiteYonedaEvaluation x) :=
  (congrArg h.extEvaluation (f.pullSmallYoneda_derived x)).trans
    (h.extEvaluation_natural k f (H.smallYonedaDerived x))

theorem finiteYonedaSymbol_natural (x : H.GrT) :
    h.finiteYonedaSymbol (f.pullGrT x) = f.pullSmallYoneda (k.finiteYonedaSymbol x) := by
  apply G.smallYonedaDerived.injective
  rw [f.pullSmallYoneda_derived,h.finiteYonedaSymbol_apply,k.finiteYonedaSymbol_apply]
  exact h.extSymbol_natural k f x

end Reductive

end
end CharTwo.AffineGroup
