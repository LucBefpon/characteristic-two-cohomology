import PhaseTwo.RegularLiftNil
import PhaseTwo.RegularApprox
import PhaseTwo.CentralCocycle

/-!
# Rigidity and lifting through a central isogeny over nil ideals

The parameter group is reductive and has perfect geometric points.
The field of its coefficients need not be the field of definition
of the isogeny. We use the latter for the linear corrections on
coordinate differences and the former for scalar cocycle splitting.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [Algebra L R] [Algebra L S] {Y : AffineGroup L B} {G : AffineGroup L C}
    {X : AffineGroup E A}

variable [CharP E 2] [IsAlgClosed E] [Algebra.FiniteType E A]
    [Algebra.FiniteType L B] [Algebra.FiniteType L C]

theorem lift_nil (red : X.Reductive) (hx : _root_.commutator (X.Point E) = ⊤)
    (hs : Y.Smooth) {π : Y.Hom G} (hπ : CentralIsogeny π)
    (i : E →+* R) (I : Ideal R) (hn : ∀ x ∈ I, IsNilpotent x)
    (g : X.Point E →* G.Point R) (hg : Family (points X) i g)
    (f : X.Point E →* Y.Point (R ⧸ I))
    (hf : Family (points X) ((Ideal.Quotient.mkₐ L I).toRingHom.comp i) f)
    (he : ∀ x, π.point (f x) = Point.extend (Ideal.Quotient.mkₐ L I) (g x)) :
    ∃! z : X.Point E →* Y.Point R, Family (points X) i z ∧
      (∀ x, π.point (z x) = g x) ∧ ∀ x, Point.extend (Ideal.Quotient.mkₐ L I) (z x) = f x := by
  have split : Splits X := CentralCocycle.split red
  obtain ⟨J,hJI,hJ,t,ht,htπ,htf⟩ := approximate hs π i I hn g hg f hf he
  let q := Ideal.Quotient.mkₐ L J
  have hq : IsNilpotent (RingHom.ker q) := by
    rw [show RingHom.ker q = J from Ideal.Quotient.mkₐ_ker L J]
    exact hJ
  obtain ⟨z,hz,hzπ,hzt⟩ := split.lift_nilpotent hx hs hπ i
    (Ideal.Quotient.mkₐ_surjective L J) hq g hg t ht htπ
  refine ⟨z,⟨hz,hzπ,fun x => ?_⟩,fun y hy =>
    CoverCommutator.unique hπ hx (fun x => (hy.2.1 x).trans (hzπ x).symm)⟩
  exact (congrArg (Point.extend (Ideal.Quotient.factorₐ L hJI)) (hzt x)).trans (htf x)

end
end PhaseTwo.RegularLift
