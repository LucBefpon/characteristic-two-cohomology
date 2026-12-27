import CharTwo.ValuativeTransfer

/-! # A maximal valuation among a family in a finite-dimensional space -/
namespace CharTwo.Valuative
noncomputable section
set_option autoImplicit false
variable {K L W ι : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] (V : Subalgebra K L)
    (hv : ∀ x : L, x ∈ V ∨ x⁻¹ ∈ V) (f : W →ₗ[K] L)

/-- The subspace of vectors of size bounded by the value c. -/
def ball (c : L) : Submodule K W :=
  V.toSubmodule.comap ((LinearMap.mulRight K c⁻¹).comp f)

theorem mem_ball {w : W} {c : L} : w ∈ ball V f c ↔ f w / c ∈ V := by
  rw [div_eq_mul_inv]
  rfl

theorem monotone {x y : L} (hx : x ≠ 0) (h : x/y ∈ V) : ball V f x ≤ ball V f y := by
  intro w hw
  apply (mem_ball V f).mpr
  rw [← div_mul_div_cancel₀ hx]
  exact V.mul_mem ((mem_ball V f).mp hw) h

include hv in
theorem maximum [Nonempty ι] [Module.Finite K W] (x : ι → W) (hx : ∀ i, f (x i) ≠ 0) :
    ∃ i, ∀ j, f (x j) / f (x i) ∈ V := by
  let := IsNoetherian.wf (inferInstance : IsNoetherian K W)
  obtain ⟨i,hi⟩ := exists_maximalFor_of_wellFoundedGT (fun _ : ι => True)
    (fun i => ball V f (f (x i))) ⟨Classical.arbitrary ι,trivial⟩
  refine ⟨i,fun j => ?_⟩
  rcases hv (f (x j)/f (x i)) with h|h
  · exact h
  rw [inv_div] at h
  apply (mem_ball V f).mp
  have hh : ball V f (f (x j)) ≤ ball V f (f (x i)) := hi.2 trivial (monotone V f (hx i) h)
  apply hh
  rw [mem_ball,div_self (hx j)]
  exact V.one_mem

end
end CharTwo.Valuative
