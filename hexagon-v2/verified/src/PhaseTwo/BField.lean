import PhaseTwo.ABDimensionGeometric
import PhaseTwo.ABDimensionLevi
import PhaseTwo.CanonicalRationalUniversal

/-!
# Ground-field dimensions, Hilbert series and the canonical module in B

The induced modules, weights and untwist live over the geometric field L.
The cohomology pieces, order quotients, canonical module and its coaction
live over K and are compared using the actual extension maps.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
open CanonicalField CharTwo.AstraSprint.Levi

variable [IsAlgClosed L] {F : (G.extendField L).Flag}

structure WeightsOverField (red : G.Reductive) (d : F.Data) : Prop where
  dimensions : ABDimension.DimensionFacts red d
  geometric :
    letI := charP_of_injective_algebraMap (algebraMap K L).injective 2
    Rev59.Release.WeightsPackage (red.extendField L) d
  canonical : Rev59.Release.CanonicalPackage G d.D
  rational : G.extAction_graded.RationalShift d.D d.D
  bar : G.cupAction_graded.ModuleShift G.cupInternal d.D d.D
  universal : ∃ (w : Omega G.extGrading d.D d.D) (hw : Generates w)
    (W : G.Representation (sections G.extGrading d.D))
    (Z : ∀ j, G.Representation (Omega G.extGrading d.D j)), UniversalActions red hw W Z
  degree : ∀ (j : ℤ) (w : Omega G.extGrading d.D j), Generates w ↔ j = d.D ∧ w ≠ 0
  baseChange : ∀ (M : Type) [Field M] [Algebra K M] [CharP M 2] (j : ℤ),
    letI := ext_noetherian red
    Function.Bijective ((compatible_ext G M).omegaChange (G.extendField M).extInternal d.D j)
  levi : ∀ {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {J : AffineGroup K B} (_redJ : J.Reductive) (ι : J.Hom G),
    IsLevi (ι.scalarExtension (AlgebraicClosure K)) →
    ABDimension.hilbert J + ABDimension.kernelSeries ι = ABDimension.sections red d

theorem theoremB_field (red : G.Reductive) (d : F.Data) : WeightsOverField red d where
  dimensions := ABDimension.theoremB red d
  geometric := by
    let := charP_of_injective_algebraMap (algebraMap K L).injective 2
    exact (theoremB (red.extendField L) d).1
  canonical := (ext_canonical red d).1
  rational := (ext_canonical red d).2.1
  bar := (ext_canonical red d).2.2.2
  universal := ext_universal_actions red d
  degree j w := (ext_generators red d j w).1
  baseChange := ext_change_bijective red d
  levi redJ ι hι := (ABDimension.hilbert_levi ι redJ red hι).trans
    (ABDimension.hilbert_series red d)

theorem theoremB_field_exists (red : G.Reductive) (L : Type) [Field L] [Algebra K L]
    [IsAlgClosed L] : ∃ (F : (G.extendField L).Flag) (d : F.Data), WeightsOverField red d := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  obtain ⟨F⟩ := flag_existence L _ (red.extendField L)
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  exact ⟨F,d,theoremB_field red d⟩

end
end PhaseTwo
