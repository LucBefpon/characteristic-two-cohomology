import PhaseTwo.CanonicalRationalGeometricAll
import PhaseTwo.CanonicalRationalComponents
import PhaseTwo.CanonicalRationalLine
import PhaseTwo.CanonicalExtDegrees
import PhaseTwo.CanonicalFixed
import PhaseTwo.ABCanonicalDerived

/-!
# Intrinsic geometric tests for the coaction on the canonical module of Ext

The tests use the action on local cohomology over the given extension field.
All ring and cohomology maps are the actual extension maps for derived Ext.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.Canonical CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {D : ℕ} {j : ℤ}
    {L : Type} [Field L] [Algebra K L]

abbrev ExtMatches (red : G.Reductive) (L : Type) [Field L] [Algebra K L]
    (W : G.Representation (sections G.extGrading D)) : Prop :=
  letI := charP_of_injective_algebraMap (algebraMap K L).injective 2
  letI := ext_noetherian red
  (compatible_ext G L).Matches (G.extendField L).extInternal
    (G.extendField L).extAction_graded W

abbrev ExtPieceMatches (red : G.Reductive) (L : Type) [Field L] [Algebra K L]
    (Z : G.Representation (Omega G.extGrading D j)) : Prop :=
  letI := charP_of_injective_algebraMap (algebraMap K L).injective 2
  letI := ext_noetherian red
  (compatible_ext G L).PieceMatches (G.extendField L).extInternal
    (G.extendField L).extAction_graded Z

theorem ext_geometric_of_shift [CharP L 2] (red : G.Reductive)
    (sep : (G.extendField L).separating) (hs : (G.extendField L).ExtCanonicalShift D) :
    (∃! W : G.Representation (sections G.extGrading D), ExtMatches red L W) ∧
      ∀ j, ∃! Z : G.Representation (Omega G.extGrading D j), ExtPieceMatches red L Z := by
  let := ext_noetherian red
  let := (FamilyFields.firstExt_splittingDomain _ (red.extendField L)).domain
  exact (compatible_ext G L).geometric_all (G.extendField L).extInternal G.extInternal
    (G.extendField L).extAction_graded sep (D := D) (p := D) (X := G.extAction)
    hs (ABCanonical.connected (G.extendField L)) (G.scalarExt_coaction L)
    (G.ext_part_stable red.smooth)

theorem ext_geometric_actions [IsAlgClosed L] {F : (G.extendField L).Flag}
    (red : G.Reductive) (d : F.Data) :
    (∃! W : G.Representation (sections G.extGrading d.D), ExtMatches red L W) ∧
      ∀ j, ∃! Z : G.Representation (Omega G.extGrading d.D j), ExtPieceMatches red L Z := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have redL := red.extendField L
  exact ext_geometric_of_shift (D := d.D) red
    ((G.extendField L).separating_of_smooth redL.smooth) (d.derived_shift redL)

end PhaseTwo.CanonicalField
