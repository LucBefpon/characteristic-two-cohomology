import CharTwo.SymbolConeChart
import CharTwo.ValuativeMaximum
import CharTwo.FiberRoots

/-!
# Projective coordinates of a cone in a single affine chart

In each valuation ring, divide by a largest coordinate. The chart
equation becomes a unit because every linear coordinate has a power
divisible by it. Hence ratios of coordinates to the chart equation
are integral over the field, and so are scalars.
-/
namespace CharTwo.Projective
noncomputable section
set_option autoImplicit false

variable {K L V : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {D : Set V}

theorem Closed.ratio (h : Closed K D) {e : V →ₗ[K] K}
    (he : ∀ x ∈ D, e x = 0 → x = 0) (r : (V →ₗ[K] K) →ₗ[K] L) (hr : r e ≠ 0)
    (ray : ∀ t : L, ∃ p : pol K V →ₐ[K] L, vanish K D ≤ RingHom.ker p ∧
      ∀ u : V →ₗ[K] K, p (coord u) = r u * t) (f : V →ₗ[K] K) :
    ∃ c : K, algebraMap K L c = r f / r e := by
  apply scalar_of_integral
  apply Valuative.integral
  intro P hp
  let I := {a : V →ₗ[K] K // r a ≠ 0}
  let : Nonempty I := ⟨⟨e,hr⟩⟩
  obtain ⟨u,hu⟩ := Valuative.maximum P hp r (fun i : I => i.val) (fun i => i.property)
  have hn : r u.val ≠ 0 := u.property
  obtain ⟨p,hpD,heval⟩ := ray (r u.val)⁻¹
  have hp' (v : V →ₗ[K] K) : p (coord v) ∈ P := by
    rw [heval,← div_eq_mul_inv]
    by_cases hv : r v = 0
    · rw [hv,zero_div];exact P.zero_mem
    exact hu ⟨v,hv⟩
  obtain ⟨n,g,hg⟩ := h.chart_power he u.val
  have hh : p (coord u.val ^ n - coord e * g) = 0 := hpD hg
  rw [map_sub,map_pow,map_mul,heval,mul_inv_cancel₀ hn,one_pow,sub_eq_zero] at hh
  have he' : p (coord e) ≠ 0 := left_ne_zero_of_mul (hh.symm ▸ one_ne_zero)
  have heq : r f / r e = p (coord f) * p g := by
    apply mul_right_cancel₀ he'
    rw [mul_assoc,mul_comm (p g),← hh,mul_one,heval,heval,← mul_assoc,div_mul_cancel₀ _ hr]
  rw [heq]
  exact P.mul_mem (hp' f) (image_mem p P hp' g)

end
end CharTwo.Projective
