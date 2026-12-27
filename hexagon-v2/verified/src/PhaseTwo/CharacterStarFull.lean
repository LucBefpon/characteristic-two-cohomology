import PhaseTwo.CharacterStarRings

/-!
# The full cohomological and Levi-kernel series over arbitrary fields

Only the flags live over an algebraically closed field. No finiteness,
normality, separability or algebraicity is assumed of the splitting fields.
-/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000
open GroundCharacter GroundFiltration
open CharTwo.AstraSprint.Levi (IsLevi)
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B} (redH : H.Reductive) (ι : H.Hom G)
    (red : G.Reductive)
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP L 2] [IsAlgClosed L] {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)
variable (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
include hs

theorem invariant_rings (σ : L ≃ₐ[K] L) :
    Rings redH ρ ρ (CartanStar.based redH F σ) :=
  Rings.of_ext redH ⟨fun q => (target redH hs q).fixed redH σ⟩

include hι in
theorem invariant_levi (σ : L ≃ₐ[K] L) :
    Restriction redH ι red ρ ρ (CartanStar.based redH F σ) :=
  Restriction.of_ext redH ι red hι (invariant_rings redH hs σ)
    (Rings.of_ext red ⟨fun q => (source redH ι red hs q).fixed redH σ⟩)
    ⟨fun q => (kernel redH ι red hs q).fixed redH σ⟩

variable {D : Type} [Field D] [Algebra K D] [CharP D 2] [Algebra D L] [IsScalarTower K D L]
    {F' : ((H.extendField D).extendField L).Flag}
    {τ : (splitTorus D F'.rank).Hom (H.extendField D).frobeniusTwist}
    (ht : UpperField.Matches F' τ)
include ht

theorem compare_rings : Rings redH ρ τ (CartanStar.compareWeights redH F F') :=
  Rings.of_ext redH ⟨fun q => (target redH hs q).reindexing redH (target redH ht q)⟩

include hι in
theorem compare_levi : Restriction redH ι red ρ τ (CartanStar.compareWeights redH F F') :=
  Restriction.of_ext redH ι red hι (compare_rings redH hs ht)
    (Rings.of_ext red ⟨fun q =>
      (source redH ι red hs q).reindexing redH (source redH ι red ht q)⟩)
    ⟨fun q => (kernel redH ι red hs q).reindexing redH (kernel redH ι red ht q)⟩

omit [CharP K 2] [Algebra K L] [IsScalarTower K D L] [IsScalarTower K E L] in
theorem Rings.sections {u : F'.P ≃ₗ[ℤ] F.P} (h : Rings redH ρ τ u)
    (d : F.Data) (d' : F'.Data) :
    mapSeries u (sectionSeries (redH.extendField D) d' τ) =
      sectionSeries (redH.extendField E) d ρ :=
  h.ext.presentation (GroundCharacter.series ht _ d').ext (GroundCharacter.series hs _ d).ext

end
end PhaseTwo.CharacterStar
