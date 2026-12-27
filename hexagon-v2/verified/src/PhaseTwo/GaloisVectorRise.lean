import PhaseTwo.GaloisVectorRecovery

/-! # Embedding the ambient algebra over the field of one label -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace Label
open GaloisAction TensorProduct.AlgebraTensorModule
variable (F : IntermediateField K E)

/-- Change the coefficients in the first tensor factor along the intermediate field inclusion. -/
def rise : (F ⊗[K] R) →ₗ[F] (E ⊗[K] R) :=
  ((cancelBaseChange K F E E R).toLinearMap.restrictScalars F).comp
    (TensorProduct.mk F E _ (1:E))

theorem rise_apply (z : F ⊗[K] R) :
    rise F z = cancelBaseChange K F E E R ((1:E) ⊗ₜ[F] z) := rfl

theorem rise_tmul (c : F) (x : R) : rise F (c ⊗ₜ[K] x) = c.val ⊗ₜ[K] x := by
  rw [rise_apply,cancelBaseChange_tmul,← Algebra.algebraMap_eq_smul_one]
  rfl

theorem rise_injective : Function.Injective (rise (R := R) F) :=
  (cancelBaseChange K F E E R).injective.comp (GaloisProjection.one_injective (K := F) E)

theorem rise_fixed {σ : E ≃ₐ[K] E} (hσ : ∀ a ∈ F, σ a = a) (z : F ⊗[K] R) :
    permute σ (rise F z) = rise F z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c x => rw [rise_tmul,permute_tmul,hσ _ c.property]

theorem cancel_permute (τ : E ≃ₐ[F] E) (z : E ⊗[F] (F ⊗[K] R)) :
    cancelBaseChange K F E E R (τ.toLinearMap.rTensor _ z) =
      permute (τ.restrictScalars K) (cancelBaseChange K F E E R z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c y =>
    rw [LinearMap.rTensor_tmul]
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul b x =>
      rw [cancelBaseChange_tmul,cancelBaseChange_tmul,permute_tmul]
      exact congrArg (fun a : E => a ⊗ₜ[K] x) (τ.toLinearMap.map_smul b c).symm

theorem mem_rise [IsGalois K E] (x : E ⊗[K] R)
    (hx : ∀ τ : E ≃ₐ[F] E, permute (τ.restrictScalars K) x = x) : x ∈ (rise F).range := by
  obtain ⟨z,rfl⟩ := (cancelBaseChange K F E E R).surjective x
  refine ⟨_,congrArg (cancelBaseChange K F E E R) (GaloisProjection.fixed_one z ?_)⟩
  intro τ
  apply (cancelBaseChange K F E E R).injective
  rw [cancel_permute,hx]

end Label
end
end PhaseTwo.GaloisBlock
