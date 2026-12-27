import PhaseTwo.CanonicalExtField
import PhaseTwo.ABDimensionRings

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

theorem dimension_tower (red : G.Reductive) (d : F.Data)
    {M E : Type} [Field M] [Algebra K M] [Field E] [Algebra M E] [IsAlgClosed E]
    {P : ((G.extendField M).extendField E).Flag} (u : P.Data) :
    d.D = u.D := by
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  exact Nat.cast_injective ((ABDimension.tate_dimension red d).symm.trans
    ((ABDimension.tate_scalar G M).trans (ABDimension.tate_dimension (red.extendField M) u)))

theorem shift_of_dimension (red : G.Reductive) {D : ℕ} (hD : ringKrullDim G.T = D) :
    G.ExtCanonicalShift D := by
  let E := AlgebraicClosure K
  obtain ⟨P⟩ := flag_existence E _ (red.extendField E)
  obtain ⟨u⟩ := P.data_exists (red.extendField E)
  have he : D = u.D := Nat.cast_injective (hD.symm.trans (ABDimension.tate_dimension red u))
  exact he.symm ▸ ext_shift red u

theorem ext_shift_scalar (red : G.Reductive) (d : F.Data)
    (M : Type) [Field M] [Algebra K M] [CharP M 2] :
    (G.extendField M).ExtCanonicalShift d.D :=
  shift_of_dimension (red.extendField M)
    ((ABDimension.tate_scalar G M).symm.trans (ABDimension.tate_dimension red d))
end
end PhaseTwo.CanonicalField
