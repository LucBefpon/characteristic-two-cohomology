import CharTwo.BarFiniteYonedaSmall

/-!
# Rational conjugation on finite Yoneda classes

The action is specified on arbitrary test algebras by conjugated
normalized cocycles. On field points a sequence is sent to that same
sequence with each coaction restricted along the conjugation morphism.
The comparison to derived self-Ext intertwines both actions.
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


theorem finiteYonedaAction_exists :
    ∃ X : G.AlgebraAction G.SmallYoneda, X.Equivariant G.extAction G.smallYonedaDerived.toAlgHom :=
  AlgebraAction.exists_of_injective _ _ G.smallYonedaDerived.injective
    (fun _ _ => G.smallYonedaDerived.surjective _)

def finiteYonedaAction : G.AlgebraAction G.SmallYoneda := G.finiteYonedaAction_exists.choose

theorem finiteYonedaAction_rational :
    RationalIso G.finiteYonedaAction G.extAction G.smallYonedaDerived :=
  rationalIso_of_equivariant G.finiteYonedaAction_exists.choose_spec

theorem finiteYonedaAction_rep (u : G.Dual) (x : G.SmallYoneda) :
    G.smallYonedaDerived (G.finiteYonedaAction.rep.action u x) =
      G.extAction.rep.action u (G.smallYonedaDerived x) :=
  (AlgebraAction.Equivariant.on_rep G.finiteYonedaAction_rational.forward u x).symm

theorem finiteYonedaAction_bar (u : G.Dual) (x : G.SmallYoneda) :
    G.smallYonedaBar (G.finiteYonedaAction.rep.action u x) =
      G.cupAction.rep.action u (G.smallYonedaBar x) := by
  apply G.barExt.injective
  rw [← G.ext_action]
  exact G.finiteYonedaAction_rep u x

theorem finiteYonedaAction_test {ι R : Type} [Fintype ι] (b : Module.Basis ι K G.Aug)
    [CommRing R] [Algebra K R] (g : G.Point R) (u : R →ₗ[K] K)
    (x : G.FiniteSequence q) (z : Bar.Yoneda.Cycle G.aug) (h : x.toAll.Checks z) :
    G.smallYonedaBar (G.finiteYonedaAction.rep.action (Dual.ofLin G (u.comp g.eval.toLinearMap))
      (G.sequenceClass x)) = Bar.cls K G.Aug (G.barTestCycle b g u z) := by
  have he : G.smallYonedaBar (G.sequenceClass x) = Bar.cls K G.Aug z :=
    (G.smallYonedaBar_sequence x).trans h.value_eq
  rw [G.finiteYonedaAction_bar,he,G.cup_action_bar_test b]

theorem finiteYonedaAction_field (g : G.Point K) :
    G.finiteYonedaAction.act g = (conjugate g).pullSmallYoneda := by
  apply AlgHom.ext
  intro x
  apply G.smallYonedaDerived.injective
  exact (AlgebraAction.Equivariant.on_act G.finiteYonedaAction_rational.forward g x).symm.trans
    ((DFunLike.congr_fun (G.ext_action_field g) _).trans ((conjugate g).pullSmallYoneda_derived x).symm)

theorem finiteYonedaAction_sequence (g : G.Point K) (x : G.FiniteSequence q) :
    G.finiteYonedaAction.act g (G.sequenceClass x) =
      G.sequenceClass (x.restrict (conjugate g).first) := by
  rw [G.finiteYonedaAction_field,Hom.pullSmallYoneda_sequence]

theorem finiteYonedaAction_frobenius (s : G.Smooth) :
    ∃! X : G.frobeniusTwist.AlgebraAction G.SmallYoneda,
      G.finiteYonedaAction.Over X G.relativeFrobenius (AlgHom.id K G.SmallYoneda) := by
  apply (G.finiteYonedaAction.frobenius_factor_iff s).mp
  apply (Representation.factors_iff_lie _ s).mpr
  intro x v
  apply G.smallYonedaBar.injective
  rw [G.finiteYonedaAction_bar,show G.cupAction.rep.action v.val (G.smallYonedaBar x) = 0
    from G.cup_deriv_zero v _,map_zero]

end
end CharTwo.AffineGroup
