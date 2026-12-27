import PhaseTwo.OrbitFieldGradedLocalComparison
import PhaseTwo.HeightTower
import PhaseTwo.GroundCharacterSection

/-! # Coefficients and homogeneous subspaces in a field tower -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open HeightField
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

def up (K E L A : Type) [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L]
    [Algebra K L] [IsScalarTower K E L] [CommRing A] [Algebra K A] :
    E ⊗[K] A →+* L ⊗[K] A :=
  intermediate (Scalar.Extends.original K E A) (Scalar.Extends.original K L A)

theorem up_extends : Scalar.Extends E L (up K E L A) :=
  intermediate_extends (Scalar.Extends.original K E A) (Scalar.Extends.original K L A)

theorem up_one (x : A) : up K E L A ((1:E) ⊗ₜ[K] x) = (1:L) ⊗ₜ[K] x :=
  intermediate_ground (Scalar.Extends.original K E A) (Scalar.Extends.original K L A) _

theorem up_tmul (c : E) (x : A) : up K E L A (c ⊗ₜ[K] x) = algebraMap E L c ⊗ₜ[K] x := by
  rw [← Scalar.smul_one,ground_scale up_extends,up_one,← Scalar.smul_one (c := algebraMap E L c)]

theorem up_space (P : Submodule K A) :
    extendSpace (up_extends (K := K) (E := E) (L := L)) (P.baseChange E) = P.baseChange L := by
  rw [← GroundCharacter.original,← GroundCharacter.original]
  exact extend_tower (Scalar.Extends.original K E A) (Scalar.Extends.original K L A) P

theorem up_mem (P : Submodule K A) (x : E ⊗[K] A) :
    up K E L A x ∈ P.baseChange L ↔ x ∈ P.baseChange E := by
  rw [← up_space (E := E),mem_ground_extend]

theorem up_part (r : ℕ) (x : E ⊗[K] Tangent m) :
    up K E L _ x ∈ part K L m r ↔ x ∈ part K E m r :=
  up_mem _ x

theorem up_component (r : ℕ) {x : L ⊗[K] Tangent m} (hx : x ∈ part K L m r)
    (v : L →ₗ[E] E) :
    up_extends.part v x ∈ part K E m r := by
  rw [part,← up_space (E := E)] at hx
  exact (mem_extendSpace up_extends _ x).mp hx v

end
end PhaseTwo.OrbitFieldGradedLocal
