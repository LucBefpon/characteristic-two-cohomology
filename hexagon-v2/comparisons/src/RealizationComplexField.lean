import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Supplying the complex field in the retained library

The precompiled subset contains Cauchy's formula. For a polynomial
without zeros, estimate the value of its reciprocal at zero on one
large circle. This suffices for the required field instance.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization
open Polynomial Filter Metric Bornology
set_option autoImplicit false

theorem complexField : IsAlgClosed ℂ := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  by_contra! he
  let f (z : ℂ) := (p.eval z)⁻¹
  have hf : Differentiable ℂ f := p.differentiable.inv he
  have h0 : 0 < ‖f 0‖ := norm_pos_iff.mpr (inv_ne_zero (he 0))
  have ht : Tendsto f (cobounded ℂ) (nhds 0) := by
    apply Filter.tendsto_inv₀_cobounded.comp
    exact tendsto_norm_atTop_iff_cobounded.mp
      (p.tendsto_norm_atTop (degree_pos_of_irreducible hp) tendsto_norm_cobounded_atTop)
  have hev : ∀ᶠ z in cobounded ℂ, ‖f z‖ < ‖f 0‖ / 2 := by
    have hn := ht.norm
    rw [norm_zero] at hn
    exact hn.eventually (gt_mem_nhds (half_pos h0))
  obtain ⟨r,_,hr⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hc := hf.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (mem_ball_self (x := (0:ℂ)) hR)
  have hb : ‖f 0‖ ≤ R * (R⁻¹ * (‖f 0‖ / 2)) := by
    conv_lhs => rw [← hc]
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le ?_
    intro z hz
    have hez : ‖z‖ = R := by rwa [mem_sphere,dist_zero_right] at hz
    rw [sub_zero,norm_smul,norm_inv,hez]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hr (show r ≤ ‖z‖ from
      hez.symm ▸ le_max_left r 1))) (inv_nonneg.mpr hR.le)
  rw [← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul] at hb
  exact (half_lt_self h0).not_ge hb

#print axioms complexField
end PhaseTwo.Manuscript.Forms.Realization
