import PhaseTwo.FrobeniusActionComparison

/-! # Equivariance and functoriality of every comparison arrow on factored actions -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable [Algebra.FiniteType K A]

theorem evaluation (red : G.Reductive) :
    RationalIso (derived (G := G) red.smooth) (cone red) red.extEvaluation :=
  ⟨AlgebraAction.Equivariant.reverse (e := red.extEvaluation.symm)
    ((derived (G := G) red.smooth).alongEquiv_equivariant red.extEvaluation.symm),
    (derived (G := G) red.smooth).alongEquiv_equivariant red.extEvaluation.symm⟩

theorem tate_evaluation (red : G.Reductive) :
    RationalIso (tate (G := G) red.smooth) (involution red) red.tateEvaluation :=
  ⟨AlgebraAction.Equivariant.reverse (e := red.tateEvaluation.symm)
    ((tate (G := G) red.smooth).alongEquiv_equivariant red.tateEvaluation.symm),
    (tate (G := G) red.smooth).alongEquiv_equivariant red.tateEvaluation.symm⟩

theorem symbol (red : G.Reductive) :
    RationalIso (graded red) (derived (G := G) red.smooth) red.extSymbol :=
  rationalIso_of_equivariant ((derived (G := G) red.smooth).alongEquiv_equivariant red.extSymbol)

theorem order_symbol (red : G.Reductive) :
    RationalIso (orderSum red) (derived (G := G) red.smooth) red.orderSumSymbol :=
  rationalIso_of_equivariant
    ((derived (G := G) red.smooth).alongEquiv_equivariant red.orderSumSymbol)

theorem order_coordinates (red : G.Reductive) :
    RationalIso (orderSum red) (graded red) G.orderSumEquiv :=
  rationalIso_of_equivariant ((equivariant_iff red.smooth (orderSum_factor red)
    (graded_factor red) G.orderSumEquiv.toAlgHom).mpr
      ((orderInduced_iff red.comparisonActions.induced).mp red.orderAction_induced))

theorem order_term (red : G.Reductive) (i : ℤ) (x : G.T) (hx : x ∈ G.orderAt i)
    (u : G.frobeniusTwist.Dual) :
    ∃ hu : (tate (G := G) red.smooth).rep.action u x ∈ G.orderAt i,
      (orderSum red).rep.action u (G.orderTerm i x hx) = G.orderTerm i _ hu := by
  obtain ⟨u,rfl⟩ := G.relativeFrobenius.dual_surjective
    (G.relativeFrobenius_injective red.smooth) u
  obtain ⟨h,he⟩ := red.orderAction_induced i x hx u
  have ht := dual_action (tate_factor (G := G) red.smooth) u x
  exact ⟨ht.symm ▸ h,(dual_action (orderSum_factor red) u _).trans
    (he.trans (G.orderTerm_congr ht.symm))⟩

variable [Algebra.FiniteType K B]

theorem cone_over (π : G.Hom H) (red : G.Reductive) (t : H.Reductive) :
    (cone red).Over (cone t) π.frobeniusTwist (π.pullNFirst red.smooth t.smooth) :=
  AlgebraAction.Over.frobeniusTwist (red.comparisonActions.cone_over t.comparisonActions π)
    red.smooth (cone_factor red) (cone_factor t)

theorem involution_over (π : G.Hom H) (red : G.Reductive) (t : H.Reductive) :
    (involution red).Over (involution t) π.frobeniusTwist (π.pullIFirst red.smooth t.smooth) :=
  AlgebraAction.Over.frobeniusTwist (red.comparisonActions.involution_over t.comparisonActions π)
    red.smooth (involution_factor red) (involution_factor t)

theorem graded_over (π : G.Hom H) (red : G.Reductive) (t : H.Reductive) :
    (graded red).Over (graded t) π.frobeniusTwist π.pullGrT :=
  AlgebraAction.Over.frobeniusTwist (π.graded_over red.comparisonActions.induced t.comparisonActions.induced)
    red.smooth (graded_factor red) (graded_factor t)

theorem orderSum_over (π : G.Hom H) (red : G.Reductive) (t : H.Reductive) :
    (orderSum red).Over (orderSum t) π.frobeniusTwist π.pullOrderSum :=
  AlgebraAction.Over.frobeniusTwist (π.orderSum_over red.orderAction_induced t.orderAction_induced)
    red.smooth (orderSum_factor red) (orderSum_factor t)

end PhaseTwo.FrobeniusAction
