import PhaseTwo.GaloisVectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Recovering the geometric summand by extension from the stabilizer field -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
open GaloisAction

/-- Scalar multiplication on the fixed vectors, valued in the original ambient space. -/
def extendFixed (i : I) : E ⊗[s.field i] s.fixedSpace i →ₗ[E] (E ⊗[K] R) :=
  LinearMap.liftBaseChange E (s.fixedSpace i).subtype

theorem extendFixed_tmul (i : I) (c : E) (x : s.fixedSpace i) :
    s.extendFixed i (c ⊗ₜ[s.field i] x) = c • x.val := rfl

theorem extendFixed_read (i : I) (c : E) (x : R) :
    s.extendFixed i (c ⊗ₜ[s.field i] s.readFixed i x) = s.pr i (c ⊗ₜ[K] x) := by
  rw [s.extendFixed_tmul,s.readFixed_apply,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem extendFixed_range (i : I) : LinearMap.range (s.extendFixed i) =
    LinearMap.range (s.pr i) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul c y => rw [s.extendFixed_tmul]; exact Submodule.smul_mem _ c (s.fixedSpace_range i y)
  rintro _ ⟨x,rfl⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul c y => exact ⟨_,s.extendFixed_read i c y⟩

variable [FiniteDimensional K E]

theorem restrict_stabilizes (i : I) (τ : E ≃ₐ[s.field i] E) :
    s.move (τ.restrictScalars K) i = i := by
  rw [← s.mem_stabilizer,← s.fixing_field,IntermediateField.mem_fixingSubgroup_iff]
  exact fun x hx => τ.commutes ⟨x,hx⟩

theorem extendFixed_permute (i : I) (τ : E ≃ₐ[s.field i] E) (x : E ⊗[s.field i] s.fixedSpace i) :
    s.extendFixed i (τ.toLinearMap.rTensor _ x) =
      permute (τ.restrictScalars K) (s.extendFixed i x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c y =>
    rw [LinearMap.rTensor_tmul,s.extendFixed_tmul,s.extendFixed_tmul,permute_smul,
      y.property.2 _ (s.restrict_stabilizes i τ)]
    rfl

end System
end
end PhaseTwo.GaloisBlock
