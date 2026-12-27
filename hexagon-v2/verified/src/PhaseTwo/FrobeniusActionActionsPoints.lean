import PhaseTwo.FrobeniusActionActionsField

/-! # Simultaneous base change on every algebra of test points -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
open HeightField HeightGraded
variable {L D : Type} [Field L] [Algebra K L] [CharP L 2]
    [CommRing D] [Algebra L D] {e : R →+* D} [Algebra.FiniteType K A]
    {J : Increasing K R} {P : Increasing L D}
    {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction D} {V : (G.extendField L).frobeniusTwist.AlgebraAction D}
variable {s : G.Smooth} {b : Base J P e} {p : InducedActions J X U} {q : InducedActions P Y V}
    (c : Compatible s b p q)
    {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
include c

theorem Compatible.reesPoint (r : P.rees →ₐ[L] T) (g : (G.extendField L).Point T) :
    b.rees_extends.point (q.rees.point r g) =
      p.rees.point (b.rees_extends.point r) (G.restrictPoint L T g) :=
  b.rees_extends.point_of_coaction p.rees q.rees c.rees r g

theorem Compatible.grPoint (r : P.Gr →ₐ[L] T) (g : (G.extendField L).Point T) :
    b.extends_theta.point (q.gr.point r g) =
      p.gr.point (b.extends_theta.point r) (G.restrictPoint L T g) :=
  b.extends_theta.point_of_coaction p.gr q.gr c.gr r g

theorem Compatible.reesTwistPoint
    (r : P.rees →ₐ[L] T) (g : (G.extendField L).frobeniusTwist.Point T) :
    b.rees_extends.point (q.reesTwist.point r g) =
      p.reesTwist.point (b.rees_extends.point r)
        (G.frobeniusTwist.restrictPoint L T ((baseIso (G := G) L s).hom.point g)) :=
  change_point (G := G) s b.rees_extends c.reesTwist r g

theorem Compatible.grTwistPoint
    (r : P.Gr →ₐ[L] T) (g : (G.extendField L).frobeniusTwist.Point T) :
    b.extends_theta.point (q.grTwist.point r g) =
      p.grTwist.point (b.extends_theta.point r)
        (G.frobeniusTwist.restrictPoint L T ((baseIso (G := G) L s).hom.point g)) :=
  change_point (G := G) s b.extends_theta c.grTwist r g

end PhaseTwo.FrobeniusAction
