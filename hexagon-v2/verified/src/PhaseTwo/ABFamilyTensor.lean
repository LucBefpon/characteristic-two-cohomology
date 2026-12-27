import PhaseTwo.ABFamilyRigidity

/-! # Ideal membership after extension to arbitrary coefficient rings -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- The tensor expansion is finite even when the algebra S is infinite-dimensional
and nonreduced. -/
theorem expansion (x : S ⊗[K] R) :
    ∃ s : Finset (Module.Basis.ofVectorSpaceIndex K S),
      ∑ j ∈ s, (Module.Basis.ofVectorSpace K S) j ⊗ₜ[K]
        slice ((Module.Basis.ofVectorSpace K S).coord j) x = x := by
  classical
  let b := Module.Basis.ofVectorSpace K S
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := R) b
  have hv (i) : e x i = slice (b.coord i) x :=
    TensorProduct.equivFinsuppOfBasisLeft_apply b _ _
  refine ⟨(e x).support, ?_⟩
  have he : e.symm (e x) = (e x).sum fun i a => b i ⊗ₜ[K] a :=
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply b _
  rw [LinearEquiv.symm_apply_apply] at he
  exact (Finset.sum_congr rfl fun i _ => congrArg (fun a => b i ⊗ₜ[K] a) (hv i).symm).trans he.symm

theorem slice_mul (u : S →ₗ[K] K) (x : S ⊗[K] R) (r : R) :
    slice u (x * ((1 : S) ⊗ₜ[K] r)) = slice u x * r := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | tmul s a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, slice_tmul, slice_tmul, smul_mul_assoc]

/-- Extending a filtered piece to S can be read on all linear coefficients. -/
theorem mem_iff (I : Ideal R) (x : S ⊗[K] R) :
    x ∈ I.map (Algebra.TensorProduct.includeRight (R := K) (A := S)) ↔
      ∀ u : S →ₗ[K] K, slice u x ∈ I := by
  constructor
  · intro hx u
    let i : R →ₐ[K] S ⊗[K] R := Algebra.TensorProduct.includeRight
    change x ∈ Submodule.span (S ⊗[K] R) (i '' (I : Set R)) at hx
    suffices ∀ y, slice u (y*x) ∈ I from by simpa only [one_mul] using this 1
    induction hx using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨r, hr, rfl⟩ := ha
      intro y
      exact (slice_mul u y r).symm ▸ I.mul_mem_left _ hr
    | zero => intro y; rw [mul_zero, map_zero]; exact I.zero_mem
    | add x z _ _ hx hz =>
      intro y
      rw [mul_add, map_add]
      exact I.add_mem (hx y) (hz y)
    | smul c x _ hx =>
      intro y
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  · intro hx
    obtain ⟨t, ht⟩ := expansion x
    rw [← ht]
    refine Ideal.sum_mem _ fun j _ => ?_
    have hm (a : S) (r : R) :
        (a ⊗ₜ[K] (1 : R)) * ((1 : S) ⊗ₜ[K] r) = a ⊗ₜ[K] r := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← hm]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hx _))

end
end PhaseTwo.ABFamily
