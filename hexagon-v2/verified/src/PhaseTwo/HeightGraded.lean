import PhaseTwo.HeightGradedEquivariant
import PhaseTwo.HeightGradedNatural
import PhaseTwo.HeightGradedTower

/-! # Scalar extension of a filtered algebra with an affine group action -/

namespace PhaseTwo.HeightGraded
noncomputable section
open CharTwo HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {U : Increasing K R} {V : Increasing L S} {e : R →+* S}

namespace Base
variable (b : Base U V e)

include b in
theorem grade_finrank (m : ℤ) :
    Module.finrank K (U.grade m) = Module.finrank L (V.grade m) :=
  ABDimension.finrank_scalar (b.gradeEquiv m)

include b in
theorem grade_finite (m : ℤ) :
    Module.Finite K (U.grade m) ↔ Module.Finite L (V.grade m) := by
  constructor
  · intro h
    exact Module.Finite.equiv (b.gradeEquiv m)
  intro h
  exact ABDimension.descend_finite (b.gradeEquiv m)

open CharTwo.AffineGroup

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
    (he : ∀ x, Y.ρ (e x) = b.scalar.coactionMap A (X.ρ x))

include he

/-- The given coaction comparison on a stable filtered algebra propagates to
both Rees rings and both associated graded algebras. The quotient arrows
are equivariant as well. -/
theorem actions (h : Stable U X) :
    ∃ (P : G.AlgebraAction U.rees) (Q : (G.extendField L).AlgebraAction V.rees)
      (Z : G.AlgebraAction U.Gr) (W : (G.extendField L).AlgebraAction V.Gr),
      ReesInduced U X P ∧ ReesInduced V Y Q ∧ U.Induced X Z ∧ V.Induced Y W ∧
      P.Equivariant Z U.proj ∧ Q.Equivariant W V.proj ∧
      (∀ a, Q.ρ (b.reesMap a) = b.rees_extends.coactionMap A (P.ρ a)) ∧
      (∀ z, W.ρ (b.theta z) = b.extends_theta.coactionMap A (Z.ρ z)) := by
  obtain ⟨P,hP⟩ := rees_exists h
  obtain ⟨Q,hQ⟩ := rees_exists ((b.stable_iff he).mp h)
  obtain ⟨Z,hZ,hPZ⟩ := hP.quotient
  obtain ⟨W,hW,hQW⟩ := hQ.quotient
  exact ⟨P,Q,Z,W,hP,hQ,hZ,hW,hPZ,hQW,b.rees_coaction he hP hQ,b.theta_coaction he hZ hW⟩

end Base
end
end PhaseTwo.HeightGraded
