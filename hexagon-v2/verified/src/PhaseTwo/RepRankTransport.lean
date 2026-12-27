import PhaseTwo.RepWeyl

/-!
# Differential ranks under conjugation

The actual orbit maps have the same kernels as their adjoint operators.
The latter transform by an invertible linear change of coordinates.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

open Module

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem same_rank_conjugate {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D E : V →ₗ[K] V) (e : V ≃ₗ[K] V) (h : ∀ v, E (e v) = e (D v)) :
    finrank K E.range = finrank K D.range := by
  have he : E.comp e.toLinearMap = e.toLinearMap.comp D := LinearMap.ext h
  have hs : e.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr e.surjective
  have hi : e.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
  rw [← LinearMap.range_comp_of_range_eq_top E hs,he,
    OrbitRank.sameRank (LinearMap.ker_comp_of_ker_eq_bot _ hi)]

omit [IsAlgClosed K] in
theorem cone_rank_conjugate (s : G.Smooth) {x y : G.lie}
    (hx : G.rsq x = 0) (hy : G.rsq y = 0) (g : G.Point K) (h : x = localAd g y) :
    finrank K ((G.coneAction s).orbitDifferential (coneEval x hx)).range =
      finrank K ((G.coneAction s).orbitDifferential (coneEval y hy)).range := by
  let := G.finite_lie
  rw [OrbitRank.sameRank (coneDifferential_ker s x hx),
    OrbitRank.sameRank (coneDifferential_ker s y hy)]
  apply same_rank_conjugate _ _ (localAdEquiv g)
  intro v
  rw [h]
  exact CharTwo.AffineGroup.localAd_ad g y v

omit [IsAlgClosed K] in
theorem involution_rank_conjugate (s : G.Smooth) {x y : G.Point K}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (h : IsConj x y) :
    finrank K ((G.involutionAction s).orbitDifferential (involutionEval x hx)).range =
      finrank K ((G.involutionAction s).orbitDifferential (involutionEval y hy)).range := by
  let := G.finite_lie
  rw [OrbitRank.sameRank (involutionDifferential_ker s x hx),
    OrbitRank.sameRank (involutionDifferential_ker s y hy)]
  obtain ⟨g,hg⟩ := isConj_iff.mp h.symm
  apply same_rank_conjugate _ _ (localAdEquiv g)
  intro v
  change localAd g v + localAd x (localAd g v) = localAd g (v + localAd y v)
  rw [map_add,← localAd_mul,← hg,inv_mul_cancel_right,localAd_mul]


end PhaseTwo.Rep
