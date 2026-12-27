import PhaseTwo.CartanTriple
import PhaseTwo.CartanDescription
import PhaseTwo.CartanMatching

/-!
# The three simultaneous orbit decompositions

The charts are built from any common set of induced-section coordinates
over the finite Galois extension. The indexing by primitive idempotents
uses no such choices.
-/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
open CohomologyHeight HeightField HeightGraded FrobeniusAction
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2] [Field L] [Algebra E L]
    [CharP L 2] [IsAlgClosed L] {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    (p : GroundSection.Presentations (red.extendField E) d)
variable {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ) [FiniteDimensional K E] [IsGalois K E]

structure Simultaneous (red : G.Reductive) (hs : UpperField.Matches F σ)
    (p : GroundSection.Presentations (red.extendField E) d) : Prop where
  ext : Description (extChart red p) red hs (extActions red).grTwist
  tate : Description (tateChart red p) red hs (tateActions red).grTwist
  bar : Description (barChart red p) red hs (barActions red).grTwist
  splitting : Matching (extChart red p) (tateChart red p) (splitGr red) red hs
  comparison : Matching (barChart red p) (extChart red p) (barGr red) red hs

theorem simultaneous : Simultaneous red hs p where
  ext := description (extChart red p) red hs (extActions red).grFactor
  tate := description (tateChart red p) red hs (tateActions red).grFactor
  bar := description (barChart red p) red hs (barActions red).grFactor
  splitting := matching _ _ _ (split_chart red p) red hs
  comparison := matching _ _ _ (bar_chart red p) red hs

end
end PhaseTwo.WeightBlock
