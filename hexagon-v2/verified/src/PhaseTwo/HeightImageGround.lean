import PhaseTwo.HeightImageTest

/-! # Exact Cartan support test over arbitrary fields, including imperfect fields -/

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

include hs hL in
theorem ground_Ext
    (p : (CohomologyHeight.H redG).Preserves (CohomologyHeight.H redH) ι.pullExt)
    (E : d.HeightIso ((H.extendField L).extUntwist (redH.extendField L).smooth))
    (z : (CohomologyHeight.H redH).Gr) :
    z ∈ p.grMap.range ↔ Supported u w
      (read (H_base redH L) (layers_Ext (redH.extendField L) d) E z) :=
  read_criterion (K := K) (L := L) (R := G.FirstExt) (S := H.FirstExt)
    (C := (G.extendField L).FirstExt) (D := (H.extendField L).FirstExt)
    (V := CohomologyHeight.H redG) (W := CohomologyHeight.H redH)
    (M := CohomologyHeight.H (redG.extendField L)) (N := CohomologyHeight.H (redH.extendField L))
    (f := ι.pullExt) (g := (ι.scalarExtension L).pullExt) (j := G.scalarExt L) (k := H.scalarExt L)
    (U := u.heightFiltration ((G.extendField L).extUntwist (redG.extendField L).smooth))
    (G' := H.extendField L) (P' := D) (d := d)
    (X := (H.extendField L).extUntwist (redH.extendField L).smooth)
    (H_base redG L) (H_base redH L) (ι.scalarExt_natural L) p
    (layers_Ext (redG.extendField L) u) (layers_Ext (redH.extendField L) d)
    (geom_preserves (redH.extendField L) (redG.extendField L) hL
      (ext_over (redH.extendField L) (redG.extendField L) (ι.scalarExtension L)) d u)
    E (Supported u w) (geometric_Ext (redH.extendField L) (redG.extendField L) hL hs E) z

include hs hL in
theorem ground_T
    (p : (CohomologyHeight.T redG).Preserves (CohomologyHeight.T redH) ι.pullT)
    (E : d.HeightIso ((H.extendField L).tateUntwist (redH.extendField L).smooth))
    (z : (CohomologyHeight.T redH).Gr) :
    z ∈ p.grMap.range ↔ Supported u w
      (read (T_base redH L) (layers_T (redH.extendField L) d) E z) :=
  read_criterion (K := K) (L := L) (R := G.T) (S := H.T)
    (C := (G.extendField L).T) (D := (H.extendField L).T)
    (V := CohomologyHeight.T redG) (W := CohomologyHeight.T redH)
    (M := CohomologyHeight.T (redG.extendField L)) (N := CohomologyHeight.T (redH.extendField L))
    (f := ι.pullT) (g := (ι.scalarExtension L).pullT) (j := G.scalarT L) (k := H.scalarT L)
    (U := u.heightFiltration ((G.extendField L).tateUntwist (redG.extendField L).smooth))
    (G' := H.extendField L) (P' := D) (d := d)
    (X := (H.extendField L).tateUntwist (redH.extendField L).smooth)
    (T_base redG L) (T_base redH L) (BarFunctor.pullT_scalar ι L) p
    (layers_T (redG.extendField L) u) (layers_T (redH.extendField L) d)
    (geom_preserves (redH.extendField L) (redG.extendField L) hL
      (tate_over (redH.extendField L) (redG.extendField L) (ι.scalarExtension L)) d u)
    E (Supported u w) (geometric_T (redH.extendField L) (redG.extendField L) hL hs E) z

include hs hL in
theorem ground_H
    (p : (CohomologyHeight.BarH redG).Preserves (CohomologyHeight.BarH redH) ι.pullH)
    (E : d.HeightIso ((H.extendField L).cupUntwist (redH.extendField L).smooth))
    (z : (CohomologyHeight.BarH redH).Gr) :
    z ∈ p.grMap.range ↔ Supported u w
      (read (BarH_base redH L) (layers_H (redH.extendField L) d) E z) :=
  read_criterion (K := K) (L := L) (R := G.H) (S := H.H)
    (C := (G.extendField L).H) (D := (H.extendField L).H)
    (V := CohomologyHeight.BarH redG) (W := CohomologyHeight.BarH redH)
    (M := CohomologyHeight.BarH (redG.extendField L)) (N := CohomologyHeight.BarH (redH.extendField L))
    (f := ι.pullH) (g := (ι.scalarExtension L).pullH) (j := G.scalarBarH L) (k := H.scalarBarH L)
    (U := u.heightFiltration ((G.extendField L).cupUntwist (redG.extendField L).smooth))
    (G' := H.extendField L) (P' := D) (d := d)
    (X := (H.extendField L).cupUntwist (redH.extendField L).smooth)
    (BarH_base redG L) (BarH_base redH L) (ι.scalarBarH_natural L) p
    (layers_H (redG.extendField L) u) (layers_H (redH.extendField L) d)
    (geom_preserves (redH.extendField L) (redG.extendField L) hL
      (bar_over (redH.extendField L) (redG.extendField L) (ι.scalarExtension L)) d u)
    E (Supported u w) (geometric_H (redH.extendField L) (redG.extendField L) hL hs E) z

end
end PhaseTwo.HeightImage
