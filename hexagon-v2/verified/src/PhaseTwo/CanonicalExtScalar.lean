import PhaseTwo.CanonicalExtDimension
import PhaseTwo.CanonicalScalarBridge

/-!
# The canonical generator after arbitrary base change

Compare geometric dimensions by the Krull dimension of the original Tate
algebra. A nonzero functional on the resulting line stays nonzero, and every
nonzero functional in that degree is again an invariant generator.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
variable [IsAlgClosed L] {F : (G.extendField L).Flag}

theorem ext_generator_scalar (red : G.Reductive) (d : F.Data)
    (M : Type) [Field M] [Algebra K M] [CharP M 2]
    {w : Omega G.extGrading d.D d.D} (hw : Generates w) :
    letI := ext_noetherian red
    Generates ((compatible_ext G M).omegaUp (G.extendField M).extInternal w) ∧
      ∀ g, (G.extendField M).extAction_graded.omegaAction d.D d.D g
        ((compatible_ext G M).omegaUp (G.extendField M).extInternal w) =
        (compatible_ext G M).omegaUp (G.extendField M).extInternal w := by
  let := ext_noetherian red
  let := (FamilyFields.firstExt_splittingDomain G red).domain
  let := (FamilyFields.firstExt_splittingDomain _ (red.extendField M)).domain
  exact (compatible_ext G M).fixed_up (G.extendField M).extAction_graded
    (G.extendField M).extInternal (ext_shift_scalar red d M) (ABCanonical.connected _) hw

theorem ext_change_bijective (red : G.Reductive) (d : F.Data)
    (M : Type) [Field M] [Algebra K M] [CharP M 2] (j : ℤ) :
    letI := ext_noetherian red
    Function.Bijective ((compatible_ext G M).omegaChange (G.extendField M).extInternal d.D j) := by
  let := ext_noetherian red
  let := (FamilyFields.firstExt_splittingDomain G red).domain
  let := (FamilyFields.firstExt_splittingDomain _ (red.extendField M)).domain
  exact (compatible_ext G M).dual_bijective G.extAction_graded (G.extendField M).extAction_graded
    (G.extendField M).extInternal (ext_shift red d) (ext_shift_scalar red d M)
    (ABCanonical.connected _) j

end
end PhaseTwo.CanonicalField
