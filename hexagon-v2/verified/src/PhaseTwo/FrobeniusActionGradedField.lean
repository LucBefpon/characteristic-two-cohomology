import PhaseTwo.FrobeniusActionLayers
import PhaseTwo.HeightGradedEquivariant

/-! # Graded actions of the relative Frobenius twist commute with field extension -/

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

theorem half_height_base (red : G.Reductive) (h : Scalar.Extends K L e)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) :
    Base (half (height red X)) (half (height (red.extendField L) Y)) e :=
  half_base ⟨h,height_scalar h he red⟩

variable (s : G.Smooth) (b : Base J P e)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hy : Y.Over V (G.extendField L).relativeFrobenius (AlgHom.id L D))
    (he : ∀ x, Y.ρ (e x) = b.scalar.coactionMap A (X.ρ x))
include hx hy he

theorem rees_change {Z : G.AlgebraAction J.rees}
    {Z' : G.frobeniusTwist.AlgebraAction J.rees}
    {W : (G.extendField L).AlgebraAction P.rees}
    {W' : (G.extendField L).frobeniusTwist.AlgebraAction P.rees}
    (hz : ReesInduced J X Z) (hz' : ReesInduced J U Z')
    (hw : ReesInduced P Y W) (hw' : ReesInduced P V W')
    (z : J.rees) :
    W'.ρ (b.reesMap z) = change (G := G) s b.rees_extends (Z'.ρ z) :=
  (change_iff (G := G) s b.rees_extends
    (rees_factor (K := K) (A := A) (R := R) hx hz hz')
    (rees_factor (K := L) (A := L ⊗[K] A) (R := D) hy hw hw')).mpr
      (b.rees_coaction he hz hw) z

theorem gr_change {Z : G.AlgebraAction J.Gr}
    {Z' : G.frobeniusTwist.AlgebraAction J.Gr}
    {W : (G.extendField L).AlgebraAction P.Gr}
    {W' : (G.extendField L).frobeniusTwist.AlgebraAction P.Gr}
    (hz : J.Induced X Z) (hz' : J.Induced U Z')
    (hw : P.Induced Y W) (hw' : P.Induced V W') (z : J.Gr) :
    W'.ρ (b.theta z) = change (G := G) s b.extends_theta (Z'.ρ z) :=
  (change_iff (G := G) s b.extends_theta
    (@gr_factor K A R _ _ _ _ _ _ G J X U Z Z' hx hz hz')
    (@gr_factor L (L ⊗[K] A) D _ _ _ _ _ _ (G.extendField L) P Y V W W' hy hw hw')).mpr
      (b.theta_coaction he hz hw) z

end PhaseTwo.FrobeniusAction
