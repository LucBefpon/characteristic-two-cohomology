import PhaseTwo.ABFamilyTensor

/-! # Scalar extension of submodules by coefficient tests -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

theorem piece_iff (P : Submodule K R) (z : S ⊗[K] R) :
    z ∈ P.baseChange S ↔ ∀ u : S →ₗ[K] K, slice u z ∈ P := by
  constructor
  · rintro ⟨t, rfl⟩ u
    induction t using TensorProduct.inductionOn with
    | tmul s r =>
      rw [LinearMap.baseChange_tmul, slice_tmul]
      exact P.smul_mem _ r.property
    | add x y hx hy =>
      rw [map_add, map_add]
      exact P.add_mem hx hy
  · intro h
    obtain ⟨T, ht⟩ := expansion z
    rw [← ht]
    exact Submodule.sum_mem _ fun j _ => Submodule.tmul_mem_baseChange_of_mem _ (h _)

/-- For ideals the algebra extension and the module extension agree. -/
theorem ideal_extension (I : Ideal R) (S : Type) [CommRing S] [Algebra K S] :
    (I.map (Algebra.TensorProduct.includeRight (R := K) (A := S))).restrictScalars S =
      (I.restrictScalars K).baseChange S := by
  apply Submodule.ext
  intro x
  exact (mem_iff I x).trans (piece_iff (I.restrictScalars K) x).symm

theorem congr_slice {T : Type} [CommRing T] [Algebra K T] (e : R ≃ₐ[K] T)
    (u : S →ₗ[K] K) (x : S ⊗[K] R) :
    slice u (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e x) = e (slice u x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul s r =>
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, slice_tmul,
      slice_tmul, map_smul]
    rfl

end
end PhaseTwo.ABFamily
