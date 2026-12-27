import PhaseTwo.ManuscriptLineProduct

/-!
# Triviality and comparison of fractional representatives
-/
namespace PhaseTwo.ManuscriptPicard.Lines
noncomputable section
open Grading
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

variable {R M N P L : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [Field L] [Algebra R L] [IsFractionRing R L]
    {I J U : Submodule R L}

variable [IsDomain R]

theorem free_iff (I : FractionUnits R) :
    classMap I = 1 ↔ Nonempty (R ≃ₗ[R] I.val) := by
  rw [classMap_one]
  constructor
  · rintro ⟨z,hz⟩
    have hn : z ≠ 0 := by
      intro h
      have he := I.mul_inv
      rw [hz,h,Submodule.span_singleton_eq_bot.mpr rfl,show (⊥ : Submodule R (FractionRing R)) = 0 from rfl,
        zero_mul] at he
      exact zero_ne_one he
    let f : R →ₗ[R] FractionRing R := LinearMap.toSpanSingleton R (FractionRing R) z
    have hf : Function.Injective f := by
      intro a b hab
      change a • z = b • z at hab
      rw [Algebra.smul_def,Algebra.smul_def] at hab
      exact IsFractionRing.injective R _ (mul_right_cancel₀ hn hab)
    have h : LinearMap.range f = I.val := by
      rw [hz]
      exact Submodule.ext fun _ => Submodule.mem_span_singleton.symm
    exact ⟨(LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ h)⟩
  rintro ⟨e⟩
  exact ⟨⟨_,Submodule.eq_span_singleton_of_surjective (f := e.toLinearMap) e.surjective⟩⟩

def one : R ≃ₗ[R] ↥(1 : Submodule R (FractionRing R)) :=
  ((free_iff (1 : FractionUnits R)).mp (map_one _)).some

def tensor (I J : FractionUnits R) : I.val ⊗[R] J.val ≃ₗ[R] (I*J).val :=
  product I.val J.mul_inv

theorem invertible (I : FractionUnits R) : Line R I.val :=
  ⟨I.inv,inferInstance,inferInstance,⟨(product I.val I.inv_mul).trans
    ((LinearEquiv.ofEq _ _ I.mul_inv).trans one.symm)⟩⟩

theorem same_class (I J : FractionUnits R) :
    classMap I = classMap J ↔ Nonempty (I.val ≃ₗ[R] J.val) := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,free_iff]
  constructor
  · rintro ⟨e⟩
    have he : ((I*J⁻¹)*J).val = I.val := by rw [inv_mul_cancel_right]
    exact ⟨(LinearEquiv.ofEq _ _ he).symm.trans ((tensor (I*J⁻¹) J).symm.trans
      ((TensorProduct.congr e.symm (LinearEquiv.refl _ _)).trans (TensorProduct.lid _ _)))⟩
  rintro ⟨e⟩
  have he : (J * J⁻¹).val = (1 : Submodule R (FractionRing R)) := by rw [mul_inv_cancel];rfl
  exact ⟨one.trans ((LinearEquiv.ofEq _ _ he).symm.trans ((tensor J J⁻¹).symm.trans
    ((TensorProduct.congr e.symm (LinearEquiv.refl _ _)).trans (tensor I J⁻¹))))⟩

end
end PhaseTwo.ManuscriptPicard.Lines
