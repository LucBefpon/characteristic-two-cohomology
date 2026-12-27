import PhaseTwo.SquarePairBase

/-! # Equivariance on all test algebras, including nonreduced ones -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {R : Type} [CommRing R] [Algebra K R]

theorem cone_equivariant : G.extAction.Equivariant (G.coneAction red.smooth) (onCone red) := by
  obtain ⟨Y,hY,he⟩ := red.extEvaluation_rational
  intro R _ _ p g
  change ((G.coneAction red.smooth).point p g).comp
    ((G.coneAction red.smooth).firstInvariants.val.comp red.extEvaluation.toAlgHom) = _
  rw [← AlgHom.comp_assoc,hY,he.forward]
  rfl

theorem group_equivariant : G.extAction.Equivariant (G.involutionAction red.smooth) (onGroup red) := by
  intro R _ _ p g
  unfold onGroup
  rw [← AlgHom.comp_assoc,G.evalT_rational red.smooth,(splitting_spec red).equivariant.forward]
  rfl

theorem Paired.act {red : G.Reductive} {x : G.Cone →ₐ[K] R} {y : G.Involutions →ₐ[K] R}
    (h : Paired red x y) (g : G.Point R) :
    Paired red ((G.coneAction red.smooth).point x g) ((G.involutionAction red.smooth).point y g) := by
  have e : x.comp (onCone red) = y.comp (onGroup red) := AlgHom.ext h
  have he : ((G.coneAction red.smooth).point x g).comp (onCone red) =
      ((G.involutionAction red.smooth).point y g).comp (onGroup red) := by
    rw [cone_equivariant red,group_equivariant red,e]
  exact fun a => DFunLike.congr_fun he a

variable [IsReduced R] [PerfectRing R 2]

theorem points_act (x : G.Cone →ₐ[K] R) (g : G.Point R) :
    points red R ((G.coneAction red.smooth).point x g) =
      (G.involutionAction red.smooth).point (points red R x) g :=
  (points_iff red _ _).mpr ((paired red x).act g)

theorem points_symm_act (y : G.Involutions →ₐ[K] R) (g : G.Point R) :
    (points red R).symm ((G.involutionAction red.smooth).point y g) =
      (G.coneAction red.smooth).point ((points red R).symm y) g :=
  (paired_symm red _).left ((paired_symm red y).act g)

end
end PhaseTwo.SquarePair
