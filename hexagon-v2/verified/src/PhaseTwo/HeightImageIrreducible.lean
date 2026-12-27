import PhaseTwo.HeightImageTest

/-! # For a proper Levi in absolutely irreducible type only scalars survive -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightField CohomologyHeight

variable [CharP K 2] [Algebra.FiniteType K A] (redH : H.Reductive)

theorem connected_Ext (z : (CohomologyHeight.H redH).Gr)
    (hz : z ∈ (CohomologyHeight.H redH).grade 0) :
    z ∈ (⊥ : Subalgebra K (CohomologyHeight.H redH).Gr) := by
  let L := AlgebraicClosure K
  obtain ⟨D⟩ := flag_existence L _ (redH.extendField L)
  obtain ⟨d⟩ := D.data_exists (redH.extendField L)
  exact connected (H_base redH L) (layers_Ext (redH.extendField L) d)
    (d.extRows (redH.extendField L)) (redH.extendField L) hz

theorem connected_T (z : (CohomologyHeight.T redH).Gr)
    (hz : z ∈ (CohomologyHeight.T redH).grade 0) :
    z ∈ (⊥ : Subalgebra K (CohomologyHeight.T redH).Gr) := by
  let L := AlgebraicClosure K
  obtain ⟨D⟩ := flag_existence L _ (redH.extendField L)
  obtain ⟨d⟩ := D.data_exists (redH.extendField L)
  exact connected (T_base redH L) (layers_T (redH.extendField L) d)
    (d.tateRows (redH.extendField L)) (redH.extendField L) hz

theorem connected_H (z : (CohomologyHeight.BarH redH).Gr)
    (hz : z ∈ (CohomologyHeight.BarH redH).grade 0) :
    z ∈ (⊥ : Subalgebra K (CohomologyHeight.BarH redH).Gr) := by
  let L := AlgebraicClosure K
  obtain ⟨D⟩ := flag_existence L _ (redH.extendField L)
  obtain ⟨d⟩ := D.data_exists (redH.extendField L)
  exact connected (BarH_base redH L) (layers_H (redH.extendField L) d)
    (CharTwo.theoremB L (H.extendField L) (redH.extendField L) D d).cohomological.choose (redH.extendField L) hz

variable [Algebra.FiniteType K B] (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (hp : ¬ Function.Injective ι.pull) (hir : AbsolutelyIrreducible G)
include hp hir

theorem constants_Ext :
    (half_preserves (HeightLevi.pullExt redH redG hι)).grMap.range = ⊥ :=
  range_bot _ (graded_Ext redH redG hι hp hir) (connected_Ext redH)

theorem constants_T :
    (half_preserves (HeightLevi.pullT redH redG hι)).grMap.range = ⊥ :=
  range_bot _ (graded_T redH redG hι hp hir) (connected_T redH)

theorem constants_H :
    (half_preserves (HeightLevi.pullH redH redG hι)).grMap.range = ⊥ :=
  range_bot _ (graded_H redH redG hι hp hir) (connected_H redH)


end
end PhaseTwo.HeightImage
