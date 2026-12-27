import PhaseTwo.SquareFieldGenerators
import PhaseTwo.SquareFieldSeparable

/-! # Finite extension tests for semilinear evaluation at a field-valued point -/
namespace PhaseTwo.PointField
noncomputable section
open CharTwo CharTwo.AffineGroup SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [CharP K 2]
variable {F : Type} [Field F] [Algebra K F]
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (f : B →+* F) (hf : ∀ c : K, f (algebraMap K B c) = algebraMap K F c ^ 2)

def dataSet (K : Type) [Field K] [Algebra K B] [Algebra.FiniteType K B] (f : B →+* F) : Set F :=
  f '' (SquareField.generators K B : Set B)

omit [CharP K 2] [Algebra K F] in
theorem data_finite : (dataSet K f).Finite :=
  ((SquareField.generators K B).finite_toSet).image f

variable (L : Type) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower K F L]

include hf in
theorem test :
    SquareField.HasRoots (dataSet K f) L ↔ ∀ b : B, ∃ z : L, z^2 = algebraMap F L (f b) := by
  let g := (algebraMap F L).comp f
  have hg (c : K) : g (algebraMap K B c) = algebraMap K L c ^ 2 := by
    rw [RingHom.comp_apply,hf,map_pow,← IsScalarTower.algebraMap_apply]
  have he := SquareField.on_generators g hg (SquareField.generated_top K B)
  refine ⟨fun h => he.mpr (fun b hb => h _ ⟨b,hb,rfl⟩),?_⟩
  rintro h _ ⟨b,_,rfl⟩
  exact h b

include hf in
theorem test_ground :
    SquareField.HasRoots (dataSet K f) F ↔ ∀ b : B, ∃ z : F, z^2 = f b := by
  simpa only [Algebra.algebraMap_self_apply] using test f hf F

end
end PhaseTwo.PointField
