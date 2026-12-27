import PhaseTwo.CartanCohomology
import PhaseTwo.CartanFiltration
import PhaseTwo.GaloisFiltrationCohomology

/-! # Filtrations by ground representations on all three cohomology rings -/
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

structure Filtered {red : G.Reductive} {hs : UpperField.Matches F σ}
    {p : GroundSection.Presentations (red.extendField E) d} (t : Simultaneous red hs p) :
    Prop where
  ext : (columns (U := H red) (D := G.FirstExtq) t.ext).Full (derived red.smooth)
  tate : (columns (U := T red) (D := (ABReview.tatePiece red)) t.tate).Full (tate red.smooth)
  bar : (columns (U := BarH red) (D := G.Hq) t.bar).Full (bar red.smooth)

theorem Simultaneous.filtered {red : G.Reductive} {hs : UpperField.Matches F σ}
    {p : GroundSection.Presentations (red.extendField E) d} (t : Simultaneous red hs p) :
    Filtered t where
  ext := filtration (U := H red) (D := G.FirstExtq) t.ext (GaloisFiltration.extBasis red)
  tate := filtration (U := T red) (D := (ABReview.tatePiece red)) t.tate (GaloisFiltration.tateBasis red)
  bar := filtration (U := BarH red) (D := G.Hq) t.bar (GaloisFiltration.barBasis red)

end
end PhaseTwo.WeightBlock
