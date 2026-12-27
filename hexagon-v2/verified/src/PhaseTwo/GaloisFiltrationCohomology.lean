import PhaseTwo.GaloisFiltrationFull
import PhaseTwo.GroundFiltrationCohomology
import PhaseTwo.GroundSequenceNegative
import PhaseTwo.HeightKernelJointExact
import PhaseTwo.ABDimensionForms

/-! # Inputs for the three field-level cohomology models -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CharTwo.Geometric CohomologyHeight HeightKernel
open GroundFiltration FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

theorem derived_stable (q : ℕ) :
    (derived (G := G) red.smooth).rep.CoeffStable (G.FirstExtq q) :=
  (FrobeniusAction.stable_iff (G := G) red.smooth (derived_factor (G := G) red.smooth) (G.FirstExtq q)).mpr
    (fun u _ hx => degree_action red.smooth hx u)

theorem bar_stable (q : ℕ) :
    (bar (G := G) red.smooth).rep.CoeffStable (G.Hq q) := by
  have he : (bar (G := G) red.smooth).rep.Intertwines
      (derived red.smooth).rep G.barExt.toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (AlgebraAction.equivariant_action.mp (bar_to_derived (G := G) red.smooth))
  rw [← HeightKernel.stable_iso G.barExt he,G.barExt_degree]
  exact derived_stable red q

theorem tate_stable (q : ℕ) :
    (tate (G := G) red.smooth).rep.CoeffStable (ABReview.tatePiece red q) := by
  have he : (derived (G := G) red.smooth).rep.Intertwines
      (tate red.smooth).rep (splitting red).toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (AlgebraAction.equivariant_action.mp (splitting_forward red))
  rw [ABReview.tatePiece,HeightKernel.stable_iso (splitting red) he]
  exact derived_stable red q

def extBasis : Basis (H red) (derived red.smooth) (extActions red).grTwist G.FirstExtq where
  induced := (extActions red).onGrTwist
  sum := extSum G
  finite := ABDimension.finite_degree red
  stable := derived_stable red
  negative := by
    let L := AlgebraicClosure K
    obtain ⟨F⟩ := flag_existence L _ (red.extendField L)
    obtain ⟨d⟩ := F.data_exists (red.extendField L)
    exact GroundSequence.half_negative (extGeo red L) red d G.extAction (G.scalarExt_coaction L)

def barBasis : Basis (BarH red) (bar red.smooth) (barActions red).grTwist G.Hq where
  induced := (barActions red).onGrTwist
  sum := barSum G
  finite := ABDimension.bar_finite red
  stable := bar_stable red
  negative := by
    let L := AlgebraicClosure K
    obtain ⟨F⟩ := flag_existence L _ (red.extendField L)
    obtain ⟨d⟩ := F.data_exists (red.extendField L)
    exact GroundSequence.half_negative (barGeo red L) red d G.cupAction (G.scalarBarH_coaction L)

def tateBasis :
    Basis (T red) (tate red.smooth) (tateActions red).grTwist (ABReview.tatePiece red) where
  induced := (tateActions red).onGrTwist
  sum := tateSum red
  finite := ABDimension.tate_finite red
  stable := tate_stable red
  negative := by
    let L := AlgebraicClosure K
    obtain ⟨F⟩ := flag_existence L _ (red.extendField L)
    obtain ⟨d⟩ := F.data_exists (red.extendField L)
    exact GroundSequence.half_negative (tateGeo red L) red d G.tateAction (G.scalarT_coaction L)

end PhaseTwo.GaloisFiltration
