import PhaseTwo.IntegrationCoverSecond
import PhaseTwo.IntegrationCoverEmbedding

/-! # The two finite projections and their common quotient -/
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

theorem finite_type : Algebra.FiniteType K (Coord red) := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  rw [← RingHom.finiteType_algebraMap,← (projection red).comp_algebraMap]
  have hf : (projection red).toRingHom.Finite := finite red
  exact hf.finiteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem finite_of_inverse {i : R →ₐ[K] Coord red} {g : Coord red →+* R}
    (h : SquareCover.Inverses i.toRingHom g) : i.Finite := by
  let := finite_type red
  let := i.toAlgebra
  let : IsScalarTower K R (Coord red) :=
    IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let := Algebra.FiniteType.of_restrictScalars_finiteType K R (Coord red)
  have : Algebra.IsIntegral R (Coord red) := by
    constructor
    intro x
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [← h.under]
    exact isIntegral_algebraMap (R := R) (A := Coord red) (x := g x)
  exact Algebra.IsIntegral.finite

theorem finite_evaluation : (evaluation red).Finite :=
  finite_of_inverse red (group_inverses red)

theorem finite_quotient : (quotient red).Finite :=
  finite_of_inverse red (fixed_inverses red)

theorem universal_evaluation : SquareCover.Universal (evaluation red).toRingHom :=
  SquareCover.universal K (group_inverses red)

theorem universal_quotient : SquareCover.Universal (quotient red).toRingHom :=
  SquareCover.universal K (fixed_inverses red)

theorem evaluation_iff : Function.Bijective (evaluation red) ↔ DerivedCover.Absolute red := by
  constructor
  · intro h
    let e := AlgEquiv.ofBijective (evaluation red) h
    apply (all_backward_iff red).mp
    intro R _ _ _ y
    let u := y.comp e.symm.toAlgHom
    have he : u.comp (evaluation red) = y := by
      apply AlgHom.ext
      intro b
      exact congrArg y (e.symm_apply_apply b)
    have hp := (match_pair red).map u
    rw [he] at hp
    exact ⟨_,hp,fun _ h' => h'.left hp⟩
  intro ha
  let := domain red
  obtain ⟨e,he,_⟩ := pair_iso red ha
  rw [(match_pair red).right (he.map (projection red))]
  exact ((trivial_iff red).mpr ha).comp e.bijective

end
end PhaseTwo.IntegrationCover
