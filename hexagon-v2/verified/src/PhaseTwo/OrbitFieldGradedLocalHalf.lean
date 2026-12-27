import PhaseTwo.OrbitFieldGradedLocalFirst
import PhaseTwo.SquareFieldSeparable

/-! # The field of a square is a quantitative test for inseparable descent -/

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
variable {E : Type} [Field E] [Algebra K E]
variable [CharP K 2]

open GaloisProjection

theorem half_projection (L : Type) [Field L] [Algebra K L]
    (h : SquareField.HasRoots (Set.univ : Set K) E) :
    ∃ f : L →ₗ[K] E, ∀ x : L, (f x)^2 = algebraMap K E (coefficient K L (x^2)) := by
  choose f hf using (fun x : L => h (coefficient K L (x^2)) (Set.mem_univ _))
  refine ⟨{
    toFun := f
    map_add' x y := SquarePair.sq_injective K ?_
    map_smul' c x := SquarePair.sq_injective K ?_
  },hf⟩
  · rw [AffineGroup.add_sq K,hf,hf,hf,AffineGroup.add_sq K,map_add,map_add]
  change (f (c • x))^2 = (c • f x)^2
  rw [hf,Algebra.smul_def,mul_pow,← map_pow,← Algebra.smul_def,map_smul,smul_eq_mul,
    map_mul,Algebra.smul_def,mul_pow,hf,map_pow]

theorem half_projection_sq {f : L →ₗ[K] E}
    (hf : ∀ x : L, (f x)^2 = algebraMap K E (coefficient K L (x^2))) (z : L ⊗[K] A) :
    (f.rTensor A z)^2 = (1:E) ⊗ₜ[K] CharTwo.slice (coefficient K L) (z^2) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,AffineGroup.add_sq K,hx,hy,AffineGroup.add_sq K,map_add,TensorProduct.tmul_add]
  | tmul c a =>
    rw [LinearMap.rTensor_tmul,sq,Algebra.TensorProduct.tmul_mul_tmul,← sq,hf,sq (c ⊗ₜ[K] a),
      Algebra.TensorProduct.tmul_mul_tmul,slice_tmul,← TensorProduct.smul_tmul,
      ← sq,Algebra.smul_def,mul_one,sq c]

variable {D : IntermediateField K L}

theorem defined_of_ground_sq [IsReduced (L ⊗[K] A)]
    (h : SquareField.HasRoots (Set.univ : Set K) D) {z : L ⊗[K] A}
    {a : A} (hz : z^2 = (1:L) ⊗ₜ[K] a) : Defined D z := by
  obtain ⟨f,hf⟩ := half_projection L h
  refine ⟨f.rTensor A z,SquarePair.sq_injective K ?_⟩
  rw [← map_pow,half_projection_sq hf,hz,slice_tmul,coefficient_one,one_smul,up_one]

theorem ground_sq_of_defined (h : ∀ y : D, ∃ c : K, y^2 = algebraMap K D c)
    {z : L ⊗[K] A} (hz : Defined D z) : ∃ a : A, z^2 = (1:L) ⊗ₜ[K] a := by
  obtain ⟨y,rfl⟩ := hz
  obtain ⟨a,ha⟩ := ground_square h y
  exact ⟨a,by rw [← map_pow,ha,up_one]⟩

end
end PhaseTwo.OrbitFieldGradedLocal
