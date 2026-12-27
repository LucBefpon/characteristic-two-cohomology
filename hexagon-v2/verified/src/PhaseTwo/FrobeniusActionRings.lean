import PhaseTwo.FrobeniusAction

/-!
# Functorial Frobenius actions on cohomology and the Tate algebra

The three actions below are acted on by the Frobenius twist of the group.
Their underlying algebras over K are unchanged.
-/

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

def bar (s : G.Smooth) : G.frobeniusTwist.AlgebraAction G.H :=
  (G.relativeFrobenius_actions s).1.exists.choose

def tate (s : G.Smooth) : G.frobeniusTwist.AlgebraAction G.T :=
  (G.relativeFrobenius_actions s).2.exists.choose

def derived (s : G.Smooth) : G.frobeniusTwist.AlgebraAction G.FirstExt :=
  (G.extAction_frobenius s).exists.choose

theorem bar_factor (s : G.Smooth) :
    G.cupAction.Over (bar s) G.relativeFrobenius (AlgHom.id K G.H) :=
  (G.relativeFrobenius_actions s).1.exists.choose_spec

theorem tate_factor (s : G.Smooth) :
    G.tateAction.Over (tate s) G.relativeFrobenius (AlgHom.id K G.T) :=
  (G.relativeFrobenius_actions s).2.exists.choose_spec

theorem derived_factor (s : G.Smooth) :
    G.extAction.Over (derived s) G.relativeFrobenius (AlgHom.id K G.FirstExt) :=
  (G.extAction_frobenius s).exists.choose_spec

theorem bar_to_derived (s : G.Smooth) :
    (bar s).Equivariant (derived s) G.barExt.toAlgHom :=
  (equivariant_iff (G := G) (R := G.H) (S := G.FirstExt)
    s (bar_factor s) (derived_factor s) G.barExt.toAlgHom).mpr G.bar_to_ext

theorem derived_to_bar (s : G.Smooth) :
    (derived s).Equivariant (bar s) G.barExt.symm.toAlgHom :=
  (equivariant_iff (G := G) (R := G.FirstExt) (S := G.H)
    s (derived_factor s) (bar_factor s) G.barExt.symm.toAlgHom).mpr G.ext_to_bar

theorem splitting_forward (red : G.Reductive) :
    (derived red.smooth).Equivariant (tate red.smooth) (splitting red).toAlgHom :=
  (equivariant_iff (G := G) (R := G.FirstExt) (S := G.T) red.smooth
    (derived_factor red.smooth) (tate_factor red.smooth) (splitting red).toAlgHom).mpr
    (splitting_spec red).equivariant.forward

theorem splitting_backward (red : G.Reductive) :
    (tate red.smooth).Equivariant (derived red.smooth) (splitting red).symm.toAlgHom :=
  (equivariant_iff (G := G) (R := G.T) (S := G.FirstExt) red.smooth
    (tate_factor red.smooth) (derived_factor red.smooth) (splitting red).symm.toAlgHom).mpr
    (splitting_spec red).equivariant.backward

variable [Algebra.FiniteType K B]

theorem bar_over (π : G.Hom H) (s : G.Smooth) (t : H.Smooth) :
    (bar s).Over (bar t) π.frobeniusTwist π.pullH :=
  (over_iff s (bar_factor s) (bar_factor t) π _).mpr π.cup_over

theorem tate_over (π : G.Hom H) (s : G.Smooth) (t : H.Smooth) :
    (tate s).Over (tate t) π.frobeniusTwist π.pullT :=
  (over_iff s (tate_factor s) (tate_factor t) π _).mpr π.tate_over

theorem derived_over (π : G.Hom H) (s : G.Smooth) (t : H.Smooth) :
    (derived s).Over (derived t) π.frobeniusTwist π.pullExt :=
  (over_iff s (derived_factor s) (derived_factor t) π _).mpr π.ext_over

end PhaseTwo.FrobeniusAction
