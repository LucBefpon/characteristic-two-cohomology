import CharTwo.ScalarTransport
import CharTwo.ArcOrbits
import CharTwo.OrbitImages

/-!
# Evaluating an involution arc over a reduced parameter algebra

Evaluation at one recovers a point of the reduced involution scheme.
The first derivative recovers a point of the reduced restricted cone.
Both formulas commute with changes of coefficients.
-/
namespace CharTwo
open Polynomial
noncomputable section
set_option autoImplicit false

namespace AffineGroup.Arc
variable {K A S : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing S] [Algebra K S] [IsReduced S] (b : G.Arc S)

def involutionAtOne : G.Involutions →ₐ[K] S :=
  (G.involutionPoints (R := S)).symm
    ⟨⟨(atScalar S (1 : K)).comp b.family⟩, by
      apply (G.point_sq_iff _).mpr
      intro a
      exact congrArg (atScalar S (1 : K)) (b.invariant a)⟩

theorem involutionAtOne_restrict (a : A) :
    b.involutionAtOne (Inversion.restrict G.σ a) = (b.family a).eval 1 := by
  change atScalar S (1 : K) (b.family a) = _
  rw [atScalar_eval,map_one]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem coneVelocity_linear (a : A) :
    b.coneVelocity (G.polyD.restrict (G.linearJet a)) = (b.family a).coeff 1 := by
  rw [b.coneVelocity_restrict,derivative,AlgHom.comp_apply,G.fromPolynomial_linear,b.linear_coeff]

variable (c : G.Arc K) [IsReduced A] (s : G.Smooth)

theorem involutionAtOne_orbit :
    c.orbit.involutionAtOne = (G.involutionAction s).orbitAt c.involution := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ x
  rw [involutionAtOne_restrict,c.orbit_one,c.orbit_involution]
  rfl

theorem involutionAtOne_injective (hc : Function.Injective (c.pullTate s)) :
    Function.Injective c.orbit.involutionAtOne := by
  let : IsReduced G.Involutions := Inversion.locus_reduced G.σ
  rw [c.involutionAtOne_orbit s]
  exact (G.involutionAction s).orbitAt_injective c.involution (G.evalTFirst s) hc G.evalT_squares

theorem coneVelocity_point (x : G.Point K) (a : A) :
    x.eval (c.orbit.coneVelocity (G.polyD.restrict (G.linearJet a))) =
      ((c.conjugated x).eval a).coeff 1 := by
  rw [coneVelocity_linear,c.conjugated_coeff]

end AffineGroup.Arc

namespace Scalar
variable {R S : Type} [CommRing R] [CommRing S]

theorem eval_map_one (f : S →+* R) (p : S[X]) :
    (p.map f).eval 1 = f (p.eval 1) := by
  rw [eval_map,← map_one f,eval₂_at_apply]

end Scalar

namespace AffineGroup.Arc
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [IsReduced A] (c : G.Arc K)

theorem involutionAtOne_point (x : G.Point K) (a : A) :
    x.eval (c.orbit.involutionAtOne (Inversion.restrict G.σ a)) =
      ((c.conjugated x).eval a).eval 1 := by
  rw [involutionAtOne_restrict,← c.orbit_eval x]
  exact (Scalar.eval_map_one x.eval.toRingHom _).symm

end AffineGroup.Arc
end
end CharTwo
