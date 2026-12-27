import PhaseTwo.IntegrationCoverAction
import PhaseTwo.IntegrationCoverBase

/-!
# Equivariance and integration on arbitrary test algebras

A lift to the parameter space gives a polynomial integration over the
coefficient algebra itself, even if that algebra has nilpotents.
-/
namespace PhaseTwo.IntegrationCover
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] LineRing.polynomial_reduced
variable (red : G.Reductive)
open Algebra.TensorProduct CharTwo.AffineGroup.AlgebraAction

def atTime (p : Coord red →ₐ[K] R) (t : R) : G.Involutions →ₐ[K] R :=
  (LineRing.sample p t).comp (polynomial red)

theorem atTime_one (p : Coord red →ₐ[K] R) : atTime red p 1 = p.comp (evaluation red) := by
  rw [atTime,evaluation,← AlgHom.comp_assoc,LineRing.sample_comp,map_one,AlgHom.comp_id]

theorem atTime_paired (p : Coord red →ₐ[K] R) (t : R) :
    Paired red ((LineRing.sample p t).comp (LineRing.ray (projection red))) (atTime red p t) :=
  (paired red).map _

theorem atTime_equivariant (p : Coord red →ₐ[K] R) (g : G.Point R) (t : R) :
    atTime red ((action red).point p g) t =
      (G.involutionAction red.smooth).point (atTime red p t) g := by
  let u := productMap p g.eval
  let v := LineRing.sample u t
  have hp : u.comp (left red) = p := AlgHom.ext (product_left p g.eval)
  have hg : Point.extend v (Point.extend CAlgHom (element red)) = g := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change LineRing.sample u t (C (element red |>.eval a)) = _
    rw [LineRing.sample_C]
    exact product_right p g.eval a
  have h := congrArg (AlgHom.comp v) (rho_polynomial red)
  rw [point_extend,hg,← AlgHom.comp_assoc,← AlgHom.comp_assoc] at h
  unfold v at h
  rw [LineRing.change_sample,LineRing.change_sample,hp] at h
  exact h

theorem scaled (p : Coord red →ₐ[K] R) :
    LineRing.Integrates red (p.comp (projection red)) ((mapAlgHom p).comp (polynomial red)) := by
  refine ⟨LineRing.geometric red _ _ (LineRing.mapped red _ (paired red) p),?_,?_⟩
  · intro S _ _ v s t
    have e (a : S) : LineRing.value ((mapAlgHom p).comp (polynomial red)) v a =
        LineRing.value (polynomial red) (v.comp p) a := by
      apply Point.ext
      change (LineRing.sample v a).comp (((mapAlgHom p).comp (polynomial red)).comp _) = _
      rw [AlgHom.comp_assoc,← AlgHom.comp_assoc,LineRing.change_sample]
      rfl
    rw [e,e,e]
    exact (polynomial_spec red).additive S _ _ _
  intro a
  change ((polynomial red (Inversion.restrict G.σ a)).map p.toRingHom).coeff 1 = _
  rw [coeff_map,(polynomial_spec red).tangent]
  rfl

theorem atTime_natural (p : Coord red →ₐ[K] R) (t : R) (v : R →ₐ[K] S) :
    v.comp (atTime red p t) = atTime red (v.comp p) (v t) := by
  rw [atTime,← AlgHom.comp_assoc,LineRing.sample_comp,atTime]

end
end PhaseTwo.IntegrationCover
