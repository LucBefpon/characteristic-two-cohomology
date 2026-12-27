import PhaseTwo.DPointwiseKernel
import PhaseTwo.DPointField
import PhaseTwo.NormalOrbitFull
import PhaseTwo.NormalOrbitConclusion
import PhaseTwo.OrbitFieldMarkedPair

/-! # The six integration tests and their refinements over arbitrary fields -/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.AstraSprint.TheoremD CharTwo.Extension.OrbitGeometry
open LineField KernelField
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open NormalField
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2] [FiniteDimensional K E] [IsGalois K E]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
variable {F : ((G.extendField E).extendField L).Flag}
    {σ : (splitTorus E F.rank).Hom (G.extendField E)}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
    (d : F.Data) (Y : G.AlgebraAction (Norm G.Cone))
    (u : LineFamily.Family G)

/-- Use the natural integration family on perfect fields for (2) and (3).
All morphisms, normalizations and filtrations are over the ground field.
The last two tests use just one dense pair or line over the splitting field. -/
def integrationTests : List Prop := [
    HasDominantEquivariantRationalMapSymm red,
    ∃! e : G.Involutions ≃ₐ[K] G.Cone, LineFamily.byMap e.toAlgHom = u,
    LineFamily.PreservesKernels red u,
    DerivedCover.Absolute red,
    Nonempty (NormalOrbit.Filtered red (G.coneAction red.smooth) d) ∨
      Nonempty (NormalOrbit.Filtered red Y d),
    AbstractVarietyIso K G,
    StableAbstractVarietyIso K G,
    A1Contractible K G.Involutions,
    NormalOrbit.SubalgebraGood red d Y (toNorm K G.Cone),
    Nonempty (NormalOrbit.Filtered red Y d),
    ∃ f : G.Involutions →ₐ[K] G.Cone, LineFamily.Integrates red (LineFamily.byMap f),
    LinesEverywhere red,
    ∀ (D : Type) [Field D] [Algebra K D] [CharP D 2] x φ,
      LineField.Canonical (red.extendField D) x φ → LineTest x φ,
    ∃ x y, Dense (red.extendField E) x ∧ Pair (red.extendField E) x y ∧ Fixes x y,
    ∃ x φ, Dense (red.extendField E) x ∧
      LineField.Canonical (red.extendField E) x φ ∧ LineTest x φ]

include hs in
theorem theoremD_absolute_tests (hY : Lift (G.coneAction red.smooth) Y)
    (hn : LineFamily.Natural u) (hu : LineFamily.Integrates red u) :
    List.TFAE (integrationTests red d Y u) := by
  have hg := NormalOrbit.tests hs red d hY.model.equivariant
  have hr := OrbitFieldMarkedPair.rational_criteria (red.extendField E)
    (show SplitField.Marked (G.extendField E) L from ⟨F,σ,hs⟩)
  have he : DerivedCover.Absolute (red.extendField E) ↔ DerivedCover.Absolute red :=
    (theoremD_extension E red).out 2 1
  unfold integrationTests
  tfae_have 1 ↔ 4 := SquarePair.dominant_iff red
  tfae_have 2 ↔ 4 := LineFamily.represented red u hn hu
  tfae_have 3 ↔ 4 := LineFamily.preserves_iff red u hn hu
  tfae_have 4 ↔ 5 := hg.out 1 2
  tfae_have 4 ↔ 6 := (theoremD_scheme_field red).out 1 2
  tfae_have 4 ↔ 7 := (theoremD_scheme_field red).out 1 3
  tfae_have 4 ↔ 8 := (theoremD_scheme_field red).out 1 4
  tfae_have 4 ↔ 9 := hg.out 1 4
  tfae_have 4 ↔ 10 := hg.out 1 5
  tfae_have 11 ↔ 4 := LineFamily.representable red
  tfae_have 12 ↔ 4 := LineField.lines_iff red
  tfae_have 4 ↔ 13 := KernelField.all_lines_iff red
  tfae_have 14 ↔ 4 := (hr.out 8 1).trans he
  tfae_have 15 ↔ 4 := (hr.out 9 1).trans he
  tfae_finish

end
end PhaseTwo
