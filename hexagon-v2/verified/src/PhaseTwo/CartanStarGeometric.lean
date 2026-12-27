import PhaseTwo.CartanStarTop
import PhaseTwo.GaloisProjectionSubmodule
import PhaseTwo.ABGeometricAlgebra
import PhaseTwo.HeightFunctor

/-! # Detecting the maximal weight after either scalar extension or Frobenius pullback -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open GroundCharacter
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable [CharP K 2] {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {X : G.frobeniusTwist.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (p : GroundSection.Isomorphism d X J P)
variable {V : G.AlgebraAction R} (h : V.Over X G.relativeFrobenius (AlgHom.id K R))

omit [CharP L 2] [IsAlgClosed L] in
include h in
theorem on_test (g : G.Point L) (x : L ⊗[K] R) :
    V.rep.onTest L g x = X.rep.onTest L (G.relativeFrobenius.point g) x := by
  have hh := (ABGeometric.equivariant_tests _ _ _).mp
    ((ABGeometric.over_equivariant _ _ _ _).mp h) L g x
  change V.rep.onTest L g (LinearMap.id.baseChange L x) =
    LinearMap.id.baseChange L ((X.alongHom G.relativeFrobenius).rep.onTest L g x) at hh
  rwa [LinearMap.baseChange_id,LinearMap.id_apply,LinearMap.id_apply,ABGeometric.along_test] at hh

include h in
theorem geometric_test (hs : UpperField.Matches F σ) (a : F.P) (x : L ⊗[K] R) :
    x ∈ (space σ X a).baseChange L ↔ ∀ t,
      V.rep.onTest L (G.restrictPoint L L (F.T.τ t)) x = (character a t : L)^2 • x := by
  rw [← original,scalar_test hs _ (HeightField.action_scalar L X)]
  apply forall_congr'
  intro t
  rw [← AlgebraAction.act_rep,HeightField.scalar_points,
    Hom.scalarExtension_point,on_test h]

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] in
theorem slice_nonzero {x : L ⊗[K] R} (hx : x ≠ 0) :
    ∃ u : L →ₗ[K] K, CharTwo.slice u x ≠ 0 := by
  by_contra! hc
  apply hx
  apply CharTwo.slice_ext
  intro u
  rw [hc,map_zero]

variable [Algebra.FiniteType K A] (red : G.Reductive) (hs : UpperField.Matches F σ)
include red hs h
open WeightBlock

theorem geometric_highest_unique (i : d.Λ) {a : F.P} (hh : d.height i.val ≤ d.height a)
    {x : L ⊗[K] R} (hx : ∀ t, V.rep.onTest L (G.restrictPoint L L (F.T.τ t)) x =
      (character a t : L)^2 • x) (hp : (project p i).baseChange L x = x)
    (hn : x ≠ 0) : a = i.val := by
  obtain ⟨u,hu⟩ := slice_nonzero hn
  apply highest_unique p red hs i hh _ _ hu
  · exact (GaloisProjection.submodule_iff _ _).mp ((geometric_test h hs a x).mpr hx) u
  exact (CharTwo.slice_natural u _ x).trans (congrArg (CharTwo.slice u) hp)

end
end PhaseTwo.CartanStar
