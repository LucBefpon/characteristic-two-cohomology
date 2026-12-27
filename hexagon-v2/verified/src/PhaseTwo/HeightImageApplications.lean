import PhaseTwo.HeightImageCharacterization

/-! # Specializations to restriction of the three cohomology rings -/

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

open HeightGraded HeightField CohomologyHeight

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive)
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (hL : IsLevi (ι.scalarExtension L))
    {D : (H.extendField L).Flag} {C : (G.extendField L).Flag}
    {d : D.Data} {u : C.Data} {w : D.P ≃ₗ[ℤ] C.P}
    (hs : Standard (ι.scalarExtension L) w d u)

include hs hL

theorem characterize_Ext
    (p : (CohomologyHeight.H redG).Preserves (CohomologyHeight.H redH) ι.pullExt)
    (E : d.HeightIso ((H.extendField L).extUntwist (redH.extendField L).smooth)) :
    Characterization p u w
      (read (H_base redH L) (layers_Ext (redH.extendField L) d) E) :=
  characterize (redH.extendField L) (redG.extendField L) hL.1 hs.torus p
    (H_base redH L) (layers_Ext (redH.extendField L) d) E (ground_Ext redH redG hL hs p E)

theorem characterize_T
    (p : (CohomologyHeight.T redG).Preserves (CohomologyHeight.T redH) ι.pullT)
    (E : d.HeightIso ((H.extendField L).tateUntwist (redH.extendField L).smooth)) :
    Characterization p u w
      (read (T_base redH L) (layers_T (redH.extendField L) d) E) :=
  characterize (redH.extendField L) (redG.extendField L) hL.1 hs.torus p
    (T_base redH L) (layers_T (redH.extendField L) d) E (ground_T redH redG hL hs p E)

theorem characterize_H
    (p : (CohomologyHeight.BarH redG).Preserves (CohomologyHeight.BarH redH) ι.pullH)
    (E : d.HeightIso ((H.extendField L).cupUntwist (redH.extendField L).smooth)) :
    Characterization p u w
      (read (BarH_base redH L) (layers_H (redH.extendField L) d) E) :=
  characterize (redH.extendField L) (redG.extendField L) hL.1 hs.torus p
    (BarH_base redH L) (layers_H (redH.extendField L) d) E (ground_H redH redG hL hs p E)

end
end PhaseTwo.HeightImage
