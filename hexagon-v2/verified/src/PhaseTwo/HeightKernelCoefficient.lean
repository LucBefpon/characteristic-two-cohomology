import PhaseTwo.ABDegreeProject

/-! # Matrix coefficients for arbitrary costandard sections -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}


/-- The projection to a costandard quotient is the restriction of a regular
matrix coefficient, whether or not its weight occurs in the kernel. -/
theorem coefficient (s : Section d V P Q μ) :
    ∃ f : M →ₗ[K] K, ∀ z : Q, (d.split V).matrix f μ z.val = (s.q z).val := by
  obtain ⟨f,hf⟩ := s.atOne.exists_extend
  refine ⟨f,fun z => funext fun g => ?_⟩
  let t : Q := ⟨V.onPoints g⁻¹ z.val,s.stable g⁻¹ _ z.property⟩
  let w : Q := ⟨(d.split V).proj μ t.val,
    (d.split V).proj_mem (fun g _ => s.stable g) t.property μ⟩
  have h : f w.val = (s.q t).val 1 := (LinearMap.congr_fun hf w).trans (s.eval_proj t)
  change f w.val = (s.q z).val g
  rw [h,show s.q t = _ from s.act g⁻¹ z,inducedAct_apply,inv_inv,mul_one]

theorem high_weight_zero (cell : BigCell d.weights) (con : d.ContractsBoth)
    (s : Section d V P Q μ) {z : Q} (hz : z.val ∈ d.weight V α)
    (hα : d.height μ < d.height α) : z.val ∈ P := by
  apply (s.ker z).mp
  obtain ⟨a,ha⟩ := (s.q z).property.1
  change L.regular a = (s.q z).val at ha
  have hmem : a ∈ d.inducedSpace μ := d.mem_inducedSpace.mpr (ha.symm ▸ (s.q z).property)
  have heig : a ∈ d.weights.eig L.regularL α := by
    intro t ht
    have he : inducedAct d.weights μ t (s.q z) = d.weights.χ α t • s.q z := by
      rw [← s.act,← map_smul]
      exact congrArg s.q (Subtype.ext ((d.weights.mem_eig _).mp hz t ht))
    apply cell.regular_injective
    funext g
    rw [L.regular_left,map_smul,Pi.smul_apply,ha]
    exact congrArg (fun v : d.nabla μ => v.val g) he
  have : a = 0 := by
    by_contra hn
    exact hα.not_ge (inducedSpace_height cell con hmem heig hn)
  exact Subtype.ext (ha.symm.trans (by rw [this,map_zero]; rfl))


end
end PhaseTwo.HeightKernel
