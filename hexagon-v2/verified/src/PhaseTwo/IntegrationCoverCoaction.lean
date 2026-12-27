import PhaseTwo.IntegrationCoverFinite
import PhaseTwo.NormalFieldActionLaw

/-! # Lifting conjugation and the complete polynomial family to the parameter space -/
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

abbrev left : Coord red →ₐ[K] Coord red ⊗[K] A := includeLeft
abbrev element : G.Point (Coord red ⊗[K] A) := ⟨includeRight⟩

theorem rho_exists :
    ∃! w : Coord red →ₐ[K] Coord red ⊗[K] A, w.comp (projection red) =
      (G.coneAction red.smooth).point ((left red).comp (projection red)) (element red) := by
  let := red.domain
  let := reduced_tensor red A
  exact lifts red (LineRing.act red _ (element red)
    (LineRing.mapped red _ (paired red) (left red)))

def rho : Coord red →ₐ[K] Coord red ⊗[K] A := (rho_exists red).exists.choose

theorem rho_projection : (rho red).comp (projection red) =
    (G.coneAction red.smooth).point ((left red).comp (projection red)) (element red) :=
  (rho_exists red).exists.choose_spec

theorem rho_evaluation : (rho red).comp (evaluation red) =
    (G.involutionAction red.smooth).point ((left red).comp (evaluation red)) (element red) := by
  let := red.domain
  let := reduced_tensor red A
  have h := (match_pair red).map (rho red)
  rw [rho_projection] at h
  exact h.right (((match_pair red).map (left red)).act (element red))

theorem rho_polynomial :
    (mapAlgHom (rho red)).comp (polynomial red) =
      (G.involutionAction red.smooth).point ((mapAlgHom (left red)).comp (polynomial red))
        (Point.extend CAlgHom (element red)) := by
  let := red.domain
  let := reduced_tensor red A
  have h := LineRing.mapped red _ (paired red) (rho red)
  rw [rho_projection] at h
  exact h.right (LineRing.act red _ (element red) (LineRing.mapped red _ (paired red) (left red)))

theorem value_over {B : Type} [CommRing B] [Algebra K B] {Y : G.AlgebraAction B}
    {i : B →ₐ[K] Coord red} (h : (rho red).comp i =
      Y.point ((left red).comp i) (element red)) (p : Coord red →ₐ[K] R) (g : G.Point R) :
    (actValue (rho red) p g).comp i = Y.point (p.comp i) g := by
  let u := productMap p g.eval
  have he : u.comp (left red) = p := AlgHom.ext (product_left p g.eval)
  have hg : Point.extend u (element red) = g := Point.ext (AlgHom.ext (product_right p g.eval))
  change (u.comp (rho red)).comp i = _
  rw [AlgHom.comp_assoc,h,Y.point_extend,← AlgHom.comp_assoc,he,hg]

theorem value_projection (p : Coord red →ₐ[K] R) (g : G.Point R) :
    (actValue (rho red) p g).comp (projection red) =
      (G.coneAction red.smooth).point (p.comp (projection red)) g :=
  value_over red (rho_projection red) p g

end
end PhaseTwo.IntegrationCover
