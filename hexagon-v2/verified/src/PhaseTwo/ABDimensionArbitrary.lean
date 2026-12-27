import PhaseTwo.ABDimensionTensor

/-! # Affine dimensions over arbitrary ground fields -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open Algebra.TensorProduct
variable {K E R S : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


/-- Pass from an arbitrary field to an algebraically closed extension via the algebraic closure. -/
theorem closed_target_dimension (K E R : Type) [Field K] [Field E] [IsAlgClosed E]
    [Algebra K E] [CommRing R] [Algebra K R] [Algebra.FiniteType K R] :
    ringKrullDim (E ⊗[K] R) = ringKrullDim R := by
  let L := AlgebraicClosure K
  let i : L →ₐ[K] E := IsAlgClosed.lift
  let : Algebra L E := i.toRingHom.toAlgebra
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let : Algebra.FiniteType L (L ⊗[K] R) := Algebra.FiniteType.baseChange L
  rw [← (cancelBaseChange K L E E R).toRingEquiv.ringKrullDim,
    closed_base_dimension L E _, algebraic_dimension K L R]

/-- Krull dimension is unchanged by any extension of scalars of affine algebras. -/
theorem scalar_dimension (K E R : Type) [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [Algebra.FiniteType K R] :
    ringKrullDim (E ⊗[K] R) = ringKrullDim R := by
  let L := AlgebraicClosure E
  rw [← algebraic_dimension E L (E ⊗[K] R), (cancelBaseChange K E L L R).toRingEquiv.ringKrullDim,
    closed_target_dimension K L R]

end
end PhaseTwo.ABDimension
