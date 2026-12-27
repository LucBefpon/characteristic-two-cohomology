import PhaseTwo.IntegrationCoverFinite

/-! # The natural map on the parameter space under any field extension -/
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
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

variable [Algebra K (Coord (red.extendField L))] [IsScalarTower K L (Coord (red.extendField L))]

theorem exists_scalar : ∃! w : Coord red →ₐ[K] Coord (red.extendField L),
    ∀ a, w (projection red a) = projection (red.extendField L) (G.scalarCone L red.smooth a) := by
  let := domain (red.extendField L)
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  have h := (LineRing.pair_base red (projection (red.extendField L)) _).mpr
    (paired (red.extendField L))
  obtain ⟨w,hw,_⟩ := lifts red h
  exact ⟨w,fun a => DFunLike.congr_fun hw a,fun _ h' =>
    unique red (AlgHom.ext fun a => (h' a).trans (DFunLike.congr_fun hw a).symm)⟩

def scalar : Coord red →ₐ[K] Coord (red.extendField L) := (exists_scalar red L).exists.choose

theorem scalar_projection (a : G.Cone) :
    scalar red L (projection red a) = projection (red.extendField L) (G.scalarCone L red.smooth a) :=
  (exists_scalar red L).exists.choose_spec a

theorem scalar_polynomial (b : G.Involutions) :
    (polynomial red b).map (scalar red L).toRingHom =
      polynomial (red.extendField L) (G.scalarI L b) := by
  let := domain (red.extendField L)
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  have h := LineRing.mapped red _ (paired red) (scalar red L)
  have e : (scalar red L).comp (projection red) =
      (G.scalarCone_extends L red.smooth).point (projection (red.extendField L)) :=
    AlgHom.ext (scalar_projection red L)
  rw [e] at h
  exact DFunLike.congr_fun (h.right ((LineRing.pair_base red _ _).mpr
    (paired (red.extendField L)))) b

theorem scalar_evaluation (b : G.Involutions) :
    scalar red L (evaluation red b) = evaluation (red.extendField L) (G.scalarI L b) := by
  let := domain (red.extendField L)
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  have h := (match_pair red).map (scalar red L)
  have e : (scalar red L).comp (projection red) =
      (G.scalarCone_extends L red.smooth).point (projection (red.extendField L)) :=
    AlgHom.ext (scalar_projection red L)
  rw [e] at h
  exact DFunLike.congr_fun (h.right ((paired_base red L _ _).mp
    (match_pair (red.extendField L)))) b

theorem scalar_quotient (a : G.FirstExt) :
    scalar red L (quotient red a) = quotient (red.extendField L) (G.scalarExt L a) := by
  change scalar red L (projection red (onCone red a)) =
    projection (red.extendField L) (onCone (red.extendField L) (G.scalarExt L a))
  rw [scalar_projection,cone_field red]

end
end PhaseTwo.IntegrationCover

