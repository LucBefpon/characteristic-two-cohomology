import SchemeMarkedTheoremC
import PhaseTwo.ManuscriptOrbitSmoothAll

/-!
# The local generator test at corresponding primes and at the four marks of 9.5

The conclusion uses the exact numerical equality appearing in the regular
local ring criterion, with the two Noetherian local rings supplied explicitly.
-/
namespace SchemeMarked
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open CharTwo.Extension.OrbitGeometry
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Span PhaseTwo.Multiplicity
open PhaseTwo.ManuscriptOrbit.Models PhaseTwo.ManuscriptOrbit.Smooth
open IsLocalRing

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]

theorem regular_generators (x : R →ₐ[K] K) :
    PhaseTwo.OrbitFieldGradedLocal.Regular x ↔
      (maximalIdeal (Stalk x)).spanFinrank = ringKrullDim (Stalk x) := by
  rw [← tangent_generators]
  exact eq_comm

variable [CharP K 2] [IsAlgClosed K]

theorem smooth_generators [IsDomain R] (x : R →ₐ[K] K) :
    SmoothNear x ↔ (maximalIdeal (Stalk x)).spanFinrank = ringKrullDim (Stalk x) :=
  (smooth_iff x).trans ((regular_iff x).symm.trans (regular_generators x))

variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {b : Null G}

theorem regular_matching (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (GroupCoord red x)) (Q : PrimeSpectrum (Coord x.property))
    (hc : IsClosed ({P} : Set (PrimeSpectrum (GroupCoord red x))))
    (hp : psiSpec red (PhaseTwo.splitting red) (PrimeSpectrum.comap (groupRes red x).toRingHom P) =
      PrimeSpectrum.comap (quotient x.property).toRingHom Q) :
    let B := Localization.AtPrime P.asIdeal
    let C := Localization.AtPrime Q.asIdeal
    IsNoetherianRing B ∧ IsNoetherianRing C ∧
    ((maximalIdeal B).spanFinrank = ringKrullDim B ↔
      (maximalIdeal C).spanFinrank = ringKrullDim C) := by
  obtain ⟨_, hB, hC, _, he, _, _, _, _, _, _, _, _, hd, hd', _⟩ :=
    theoremC_closed red x P Q hc hp
  refine ⟨hB, hC, ?_⟩
  rw [he, hd, hd']

theorem smooth_matching (red : G.Reductive) (x : Null G)
    (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K)
    (hp : psiSpec red (PhaseTwo.splitting red)
      (PrimeSpectrum.comap (groupRes red x).toRingHom (primeOf c)) =
      PrimeSpectrum.comap (quotient x.property).toRingHom (primeOf l)) :
    SmoothNear c ↔ SmoothNear l := by
  let := group_finite red x
  let := lie_finite red x
  let := group_domain red x
  let := coord_domain red x
  rw [smooth_generators, smooth_generators]
  exact (regular_matching red x _ _ (primeOf_closed c) hp).2.2

/-- All four points in Corollary 9.5, with the two different lattice tests. -/
theorem corollary95_generators (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n ^ 2 = 1)
    (hc : IsConj (expPoint red b).val n) :
    let I := Stalk (involutionEval n hi)
    let N := Stalk (coneEval b.val b.property)
    let T := Stalk (tateMark n hi)
    let H := Stalk (extMark red b)
    IsNoetherianRing I ∧ IsNoetherianRing N ∧ IsNoetherianRing T ∧ IsNoetherianRing H ∧
    ((maximalIdeal I).spanFinrank = ringKrullDim I ↔ VarietySmoothCriterion d w) ∧
    ((maximalIdeal N).spanFinrank = ringKrullDim N ↔ VarietySmoothCriterion d w) ∧
    ((maximalIdeal T).spanFinrank = ringKrullDim T ↔ SpectrumSmoothCriterion d w) ∧
    ((maximalIdeal H).spanFinrank = ringKrullDim H ↔ SpectrumSmoothCriterion d w) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := G.T_finiteType
  let := ext_finite red
  obtain ⟨_, _⟩ := paired_domains red
  let := (evalExt_injective red).isDomain (evalExt red)
  let := (evalT_injective red).isDomain G.evalT
  let := Algebra.FiniteType.isNoetherianRing K G.Involutions
  let := Algebra.FiniteType.isNoetherianRing K G.Cone
  let := Algebra.FiniteType.isNoetherianRing K G.T
  let := Algebra.FiniteType.isNoetherianRing K G.FirstExt
  obtain ⟨hI, hN, hT, hH⟩ := cor_smooth red d hn hi hc
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    (smooth_generators _).symm.trans hI, (smooth_generators _).symm.trans hN,
    (smooth_generators _).symm.trans hT, (smooth_generators _).symm.trans hH⟩

end
end SchemeMarked

#print axioms SchemeMarked.regular_generators
#print axioms SchemeMarked.smooth_generators
#print axioms SchemeMarked.regular_matching
#print axioms SchemeMarked.smooth_matching
#print axioms SchemeMarked.corollary95_generators
