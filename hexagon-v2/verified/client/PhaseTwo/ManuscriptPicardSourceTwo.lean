import PhaseTwo.ManuscriptPicardReduction
import PhaseTwo.ManuscriptEarlyFormsRootCartan
import PhaseTwo.ManuscriptNormalWeights
import PhaseTwo.SemisimpleUniversal

/-!
# Root data for a ground-field simply connected cover in characteristic two

Simple connectivity ascends by the semisimple extension theorem. All
root geometry and the integral fundamental weight coordinates therefore
follow from the ground-field cover, including over imperfect fields.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

open _root_.PhaseTwo.DerivedCover CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Manuscript.Forms

variable [CharP K 2] [Algebra.FiniteType K A]

theorem geometry_two [IsAlgClosed K] (red : G.Reductive) {F : G.Flag} (d : F.Data) :
    Geometry d := by
  let := red.domain
  obtain ⟨hr,hd⟩ := root_structure K G red F d
  exact ⟨⟨hr.central,(hr.spaces hd).support⟩,red.smooth,G.separating_of_reduced,hd⟩

theorem source_two (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.FiniteType K B] (red : G.Reductive)
    {ρ : H.Hom (Commutator.group red)} (hρ : SchemeCover ρ) :
    ∃ (F : (H.extendField L).Flag) (d : F.Data), Geometry d ∧ Function.Bijective (restriction d) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have hs := hρ.semisimple red
  have hc := (simplyConnected_extension_iff L hs).mpr hρ.simply
  have hu := hs.extendField L
  obtain ⟨⟨F⟩,hd⟩ := root_data_existence L (H.extendField L) hu.reductive
  obtain ⟨d⟩ := hd F
  exact ⟨F,d,geometry_two hu.reductive d,ManuscriptNormal.coordinates hu hc d⟩

end PhaseTwo.ManuscriptPicard.Unipotent
