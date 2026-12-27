import PhaseTwo.HeightGradedGrade
import PhaseTwo.HeightGradedInduced
import PhaseTwo.HeightRational

/-! # Rational equivariance of the two coefficient-extension maps -/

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

open CharTwo.AffineGroup

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
    (he : ∀ x, Y.ρ (e x) = b.scalar.coactionMap A (X.ρ x))

include he

theorem action_part (p : L →ₗ[K] K) (u : (G.extendField L).Dual) (x : R) :
    b.scalar.part p (Y.rep.action u (e x)) = X.rep.action (G.lowerDual L p u) x := by
  change b.scalar.part p (Bar.FiniteGroup.slice u.lin (Y.ρ (e x))) = _
  rw [he,b.scalar.coactionMap_part G]
  rfl

theorem stable_iff : Stable U X ↔ Stable V Y := by
  constructor
  · intro h m x hx u
    rw [← b.layers m] at hx ⊢
    exact extended_stable b.scalar he (fun v a ha => h m a ha v) u x hx
  intro h m x hx u
  rw [← b.mem_iff,← upper_action b.scalar he]
  exact h _ _ (b.mem _ hx) _

variable {P : G.AlgebraAction U.rees} {Q : (G.extendField L).AlgebraAction V.rees}
    {Z : G.AlgebraAction U.Gr} {W : (G.extendField L).AlgebraAction V.Gr}

theorem rees_coaction (hP : ReesInduced U X P) (hQ : ReesInduced V Y Q)
    (z : U.rees) : Q.ρ (b.reesMap z) = b.rees_extends.coactionMap A (P.ρ z) := by
  apply b.rees_extends.coaction_of_part P Q
  intro p u x
  apply rees_ext
  intro m
  rw [b.rees_part,hQ,b.coeff,hP,b.action_part he]

theorem theta_coaction (hZ : U.Induced X Z) (hW : V.Induced Y W)
    (z : U.Gr) : W.ρ (b.theta z) = b.extends_theta.coactionMap A (Z.ρ z) := by
  apply b.extends_theta.coaction_of_part Z W
  intro p u x
  induction x using U.induction with
  | zero => simp only [map_zero]
  | add a c ha hc =>
    have ht : b.theta (a+c) = b.theta a + b.theta c := b.theta.map_add' a c
    rw [ht,map_add,map_add,map_add,ha,hc]
  | hom m a =>
    rw [b.theta_term]
    obtain ⟨_,h⟩ := hW m ⟨_,b.mem m a.property⟩ u
    obtain ⟨_,k⟩ := hZ m a (G.lowerDual L p u)
    rw [h,k,b.part_term]
    exact congrArg (U.term m) (Subtype.ext (b.action_part he p u a.val))

variable {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]

theorem rees_point (hP : ReesInduced U X P) (hQ : ReesInduced V Y Q)
    (p : V.rees →ₐ[L] T) (g : (G.extendField L).Point T) :
    b.rees_extends.point (Q.point p g) =
      P.point (b.rees_extends.point p) (G.restrictPoint L T g) :=
  b.rees_extends.point_of_coaction P Q (b.rees_coaction he hP hQ) p g

theorem theta_point (hZ : U.Induced X Z) (hW : V.Induced Y W)
    (p : V.Gr →ₐ[L] T) (g : (G.extendField L).Point T) :
    b.extends_theta.point (W.point p g) =
      Z.point (b.extends_theta.point p) (G.restrictPoint L T g) :=
  b.extends_theta.point_of_coaction Z W (b.theta_coaction he hZ hW) p g

end Base
end
end PhaseTwo.HeightGraded
