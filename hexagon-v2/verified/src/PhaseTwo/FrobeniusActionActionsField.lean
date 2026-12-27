import PhaseTwo.FrobeniusActionActions

/-! # The canonical half-height actions under an arbitrary extension of fields -/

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

/-- Simultaneous base change of the two graded actions and the two Rees actions. -/
structure Compatible (s : G.Smooth) (b : Base J P e) (p : InducedActions J X U)
    (q : InducedActions P Y V) : Prop where
  rees (z : J.rees) : q.rees.ρ (b.reesMap z) = b.rees_extends.coactionMap A (p.rees.ρ z)
  gr (z : J.Gr) : q.gr.ρ (b.theta z) = b.extends_theta.coactionMap A (p.gr.ρ z)
  reesTwist (z : J.rees) :
    q.reesTwist.ρ (b.reesMap z) = change (G := G) s b.rees_extends (p.reesTwist.ρ z)
  grTwist (z : J.Gr) :
    q.grTwist.ρ (b.theta z) = change (G := G) s b.extends_theta (p.grTwist.ρ z)

theorem compatible (s : G.Smooth) (b : Base J P e)
    (he : ∀ x, Y.ρ (e x) = b.scalar.coactionMap A (X.ρ x))
    (p : InducedActions J X U) (q : InducedActions P Y V) :
    Compatible s b p q where
  rees := b.rees_coaction he p.onRees q.onRees
  gr := b.theta_coaction he p.onGr q.onGr
  reesTwist := (change_iff (G := G) s b.rees_extends p.reesFactor q.reesFactor).mpr
    (b.rees_coaction he p.onRees q.onRees)
  grTwist := (change_iff (G := G) s b.extends_theta p.grFactor q.grFactor).mpr
    (b.theta_coaction he p.onGr q.onGr)

theorem heightActions_change (red : G.Reductive)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hy : Y.Over V (G.extendField L).relativeFrobenius (AlgHom.id L D))
    (h : Scalar.Extends K L e)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) :
    Compatible red.smooth (half_height_base red h he)
      (heightActions red hx) (heightActions (red.extendField L) hy) :=
  compatible red.smooth (half_height_base red h he) he _ _

end PhaseTwo.FrobeniusAction
