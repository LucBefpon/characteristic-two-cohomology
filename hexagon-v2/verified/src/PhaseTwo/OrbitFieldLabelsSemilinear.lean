import PhaseTwo.GaloisAction
import PhaseTwo.OrbitFieldMarkedPair

/-! Semilinear action on any affine scalar extension and its ideals. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K E R S : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra E S]
    {j : R →+* S} (h : Scalar.Extends K E j)
    (σ τ : E ≃ₐ[K] E)

def coefficient : S ≃+* S where
  toFun x := h.equiv (permute σ (h.equiv.symm x))
  invFun x := h.equiv (permute σ.symm (h.equiv.symm x))
  left_inv x := by simp [symm_permute]
  right_inv x := by simp [permute_symm]
  map_add' x y := by simp
  map_mul' x y := by simp

theorem coefficient_apply (x : S) :
    coefficient h σ x = h.equiv (permute σ (h.equiv.symm x)) := rfl

theorem coefficient_ground (x : R) : coefficient h σ (j x) = j x := by
  rw [coefficient_apply,← h.equiv_one,AlgEquiv.symm_apply_apply,permute_tmul,map_one]

theorem coefficient_smul (c : E) (x : S) :
    coefficient h σ (c • x) = σ c • coefficient h σ x := by
  rw [coefficient_apply,map_smul,permute_smul,map_smul,coefficient_apply]

theorem coefficient_one (x : S) : coefficient h (1 : E ≃ₐ[K] E) x = x := by
  rw [coefficient_apply,permute_one,AlgEquiv.apply_symm_apply]

theorem coefficient_mul (x : S) :
    coefficient h (σ*τ) x = coefficient h σ (coefficient h τ x) := by
  rw [coefficient_apply,coefficient_apply,coefficient_apply,AlgEquiv.symm_apply_apply,permute_mul]

theorem coefficient_comp :
    (coefficient h σ).toRingHom.comp j = j := RingHom.ext (coefficient_ground h σ)

theorem coefficient_scalar (x : E) :
    coefficient h σ (algebraMap E S x) = algebraMap E S (σ x) := by
  rw [Algebra.algebraMap_eq_smul_one,coefficient_smul,map_one,Algebra.algebraMap_eq_smul_one]

def translate (I : Ideal S) : Ideal S := I.map (coefficient h σ).toRingHom

theorem translate_mem (I : Ideal S) (x : S) :
    coefficient h σ x ∈ translate h σ I ↔ x ∈ I :=
  Ideal.apply_mem_of_equiv_iff (f := coefficient h σ)

theorem translate_one (I : Ideal S) : translate h (1 : E ≃ₐ[K] E) I = I := by
  ext x
  simpa only [coefficient_one] using translate_mem h (1 : E ≃ₐ[K] E) I x

theorem translate_mul (I : Ideal S) : translate h (σ*τ) I = translate h σ (translate h τ I) := by
  unfold translate
  rw [Ideal.map_map]
  exact congrArg (fun f => Ideal.map f I) (RingHom.ext (coefficient_mul h σ τ))

theorem translate_le {I J : Ideal S} : translate h σ I ≤ translate h σ J ↔ I ≤ J :=
  ⟨fun e _ hx => (translate_mem h σ J _).mp (e ((translate_mem h σ I _).mpr hx)),Ideal.map_mono⟩

theorem translate_map (I : Ideal R) : translate h σ (I.map j) = I.map j := by
  rw [translate,Ideal.map_map,coefficient_comp]

end
end PhaseTwo.OrbitFieldLabels
