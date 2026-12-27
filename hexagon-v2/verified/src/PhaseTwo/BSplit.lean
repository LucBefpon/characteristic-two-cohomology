import PhaseTwo.BGround
import PhaseTwo.GroundCharacterSeries
import PhaseTwo.GroundFiltrationFull
import PhaseTwo.UpperFieldComplete
import PhaseTwo.SplitFieldLevi
import PhaseTwo.UpperFieldTorusMaximal
import PhaseTwo.UpperFieldInduction

/-!
# Theorem B over a splitting field, without any perfection requirement

Use the relative twist in place of an inverse on ground-field scalars.
A split maximal torus is enough to choose the chart, and a finite Galois
field where this is possible is constructed unconditionally.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open GroundFiltration HeightField FrobeniusAction UpperField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (red : G.Reductive) (d : F.Data)

structure SplitWeights (red : G.Reductive) (d : F.Data)
    (σ : (splitTorus K F.rank).Hom G.frobeniusTwist) : Prop where
  ground : GroundWeights red d
  chart : Matches F σ
  maximal : SplitMaximal L σ
  torus : (asSplit σ).Maximal
  positive : (chart.plus red d).scheme.Smooth ∧
    ((chart.plus red d).incl.scalarExtension L).SchemeBorel
  negative : (chart.minus red d).scheme.Smooth ∧
    ((chart.minus red d).incl.scalarExtension L).SchemeBorel
  opposite : (asSplit σ).Opposite (chart.plus red d) (chart.minus red d)
  radical : (chart.upper_pair red d).injection.UnipotentRadical
  highest : (chart.subgroup red d).scheme.Smooth ∧ Upper (chart.subgroup red d).incl F ∧
    ∃ t : UpperField.Triple red (chart.subgroup red d).incl d, Nonempty (SplitTriple t)
  covariance : ∀ μ : F.P, GroundSection.induced d μ =
    UpperField.sections (chart.minus red d).incl (chart.lower_character red d μ)
  sections : Nonempty (GroundSection.Presentations red d)
  ext : Through d (derived red.smooth).rep ⊤ G.FirstExtq
  bar : Through d (bar red.smooth).rep ⊤ G.Hq
  tate : Through d (tate red.smooth).rep ⊤ (ABReview.tatePiece red)
  characters : GroundCharacter.Identity red d σ

theorem theoremB_split (hs : Matches F σ) : SplitWeights red d σ where
  ground := theoremB_ground red d
  chart := hs
  maximal := hs.maximal red
  torus := (hs.maximal red).ground
  positive := ⟨hs.plus_smooth red d,hs.plus_borel red d⟩
  negative := ⟨hs.minus_smooth red d,hs.minus_borel red d⟩
  opposite := hs.opposite red d
  radical := hs.upper_radical red d
  highest := hs.highest red d
  covariance := hs.induced red d
  sections := GroundSection.presentations red d hs
  ext := ext_good red d hs
  bar := bar_good red d hs
  tate := tate_good red d hs
  characters := GroundCharacter.series hs red d

theorem theoremB_marked (h : SplitField.Marked G L) :
    ∃ (F : (G.extendField L).Flag) (d : F.Data)
      (σ : (splitTorus K F.rank).Hom G.frobeniusTwist), SplitWeights red d σ := by
  obtain ⟨P,u,τ,ht,_⟩ := h.matches_chart red
  exact ⟨P,u,τ,theoremB_split red u ht⟩

variable [Algebra.IsAlgebraic K L]

theorem theoremB_separably_closed [IsSepClosed K] :
    ∃ (F : (G.extendField L).Flag) (d : F.Data)
      (σ : (splitTorus K F.rank).Hom G.frobeniusTwist), SplitWeights red d σ :=
  theoremB_marked red (SplitField.separably_closed red)

theorem theoremB_galois :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
      ∃ (F : ((G.extendField E).extendField L).Flag) (d : F.Data)
        (σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist),
        SplitWeights (red.extendField E) d σ := by
  obtain ⟨E,hf,hg,hm⟩ := SplitField.exists_galois (L := L) red
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  exact ⟨E,hf,hg,theoremB_marked (red.extendField E) hm⟩

end
end PhaseTwo
