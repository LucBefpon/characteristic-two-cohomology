import PhaseTwo.OrbitFieldTwistQuotient

/-! # The Frobenius twist acts on the invariant rings of arbitrary orbit forms -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit FrobeniusAction
variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)


def ConeForm.twist : G.frobeniusTwist.AlgebraAction c.ring :=
  (quotient_twist red.smooth c.onto c.ext_equiv (derived_factor red.smooth)).exists.choose

def GroupForm.twist : G.frobeniusTwist.AlgebraAction g.ring :=
  (quotient_twist red.smooth g.tate_onto g.tate_equiv (tate_factor red.smooth)).exists.choose

theorem ConeForm.factor : c.representation.Over c.twist G.relativeFrobenius (AlgHom.id K c.ring) :=
  (quotient_twist red.smooth c.onto c.ext_equiv (derived_factor red.smooth)).exists.choose_spec

theorem GroupForm.factor : g.representation.Over g.twist G.relativeFrobenius (AlgHom.id K g.ring) :=
  (quotient_twist red.smooth g.tate_onto g.tate_equiv (tate_factor red.smooth)).exists.choose_spec

theorem ConeForm.twist_ext : (derived red.smooth).Equivariant c.twist c.fromExt :=
  (FrobeniusAction.equivariant_iff red.smooth (derived_factor red.smooth) c.factor _).mpr c.ext_equiv

theorem GroupForm.twist_ext : (derived red.smooth).Equivariant g.twist g.fromExt :=
  (FrobeniusAction.equivariant_iff red.smooth (derived_factor red.smooth) g.factor _).mpr g.ext_equiv

theorem GroupForm.twist_tate : (tate red.smooth).Equivariant g.twist g.fromTate :=
  (FrobeniusAction.equivariant_iff red.smooth (tate_factor red.smooth) g.factor _).mpr g.tate_equiv

theorem Forms.twist_rational : RationalIso f.cone.twist f.group.twist f.equiv :=
  rationalIso_of_equivariant
    ((FrobeniusAction.equivariant_iff red.smooth f.cone.factor f.group.factor _).mpr
      f.rational.forward)

theorem ConeForm.twist_unique {U : G.frobeniusTwist.AlgebraAction c.ring}
    (h : c.representation.Over U G.relativeFrobenius (AlgHom.id K c.ring)) : U = c.twist :=
  factor_unique red.smooth h c.factor

theorem GroupForm.twist_unique {U : G.frobeniusTwist.AlgebraAction g.ring}
    (h : g.representation.Over U G.relativeFrobenius (AlgHom.id K g.ring)) : U = g.twist :=
  factor_unique red.smooth h g.factor

end
end PhaseTwo.OrbitField
