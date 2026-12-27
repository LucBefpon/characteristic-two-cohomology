import CharTwo.SymbolOrbitDetector

/-!
# A reciprocal equation for two paths of the same weight

Rescaling both parameters by t multiplies the nth component by t^n.
Interchanging the two affine charts on the parameter ratio therefore
gives a reciprocal polynomial identity. A nonzero component at both
ends and a positive order force a zero at a nonzero intermediate ratio.
-/
namespace CharTwo.AffineGroup.Flag.Path.Scaled
open Point CharTwo.Lattice Symbol Polynomial
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {π : Action K (G.Point K) V} {i a : F.P} {x : V} {P Q : G.Point K[X]} {m : ℕ}
    (s : d.weights.Split π) (reg : RegularCoefficients π)
    (h : Scaled F a P) (k : Scaled F a Q) (ha : a ≠ 0) (hx : x ∈ d.weights.eig π i)

include reg h ha hx

theorem component_at (m : ℕ) (t : K) :
    s.proj (ray i a m) (π (specializeAt t P) x) = t^m • component s i a P x m := by
  have he : specializeAt t P = specializeAt 1 (Path.scale P t) := by rw [scale_at,mul_one]
  rw [he]
  change component s i a (Path.scale P t) x m = _
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro e
  obtain ⟨p,hp,ep⟩ := h.coordinates s reg ha hx e
  obtain ⟨q,hq,eq⟩ := (h.scale t).coordinates s reg ha hx e
  have hh : q = p.comp (C t * X) := by
    apply Polynomial.funext
    intro z
    rw [eval_comp,eval_mul,eval_C,eval_X,hp,hq,scale_at]
  rw [map_sub,map_smul,eq,ep,hh,comp_C_mul_X_coeff,smul_eq_mul,mul_comm,sub_self]

include k in
theorem reciprocal (m : ℕ) (c : Kˣ) :
    s.proj (ray i a m) (π (specializeAt (c : K) P * specializeAt 1 Q) x) =
      (c : K)^m • s.proj (ray i a m) (π (specializeAt 1 P * specializeAt (↑(c⁻¹) : K) Q) x) := by
  have he := (h.mul (k.scale (↑(c⁻¹) : K))).component_at s reg ha hx m (c : K)
  rw [component,map_mul (specializeAt (c : K)),map_mul (specializeAt (1 : K)),scale_at,scale_at,← Units.val_mul,inv_mul_cancel,Units.val_one,
    mul_one] at he
  exact he

omit reg h ha hx in
theorem reciprocal_root [IsAlgClosed K] {p q : K[X]} (hp : p.eval 0 ≠ 0) (hq : q.eval 0 ≠ 0)
    (hm : 0 < m) (he : ∀ z : Kˣ, p.eval (z : K) = (z : K)^m * q.eval (↑(z⁻¹) : K)) :
    ∃ c : K, c ≠ 0 ∧ p.eval c = 0 := by
  have hdeg : p.degree ≠ 0 := by
    intro h₀
    have hp' := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr h₀.le)
    have hq' : q = X^m * C (p.coeff 0) := by
      apply poly_units_ext
      intro z
      have h := he z⁻¹
      rw [inv_inv,hp',eval_C] at h
      rw [eval_mul,eval_pow,eval_X,eval_C,h,← mul_assoc,← mul_pow,← Units.val_mul,mul_inv_cancel,
        Units.val_one,one_pow,one_mul]
    apply hq
    rw [hq',eval_mul,eval_pow,eval_X,zero_pow hm.ne',zero_mul]
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root p hdeg
  exact ⟨c,by intro h; subst c; exact hp hc,hc⟩

include k in
theorem cancel_component [IsAlgClosed K] (hm : 0 < m) (e : V →ₗ[K] K)
    (hp : e (component s i a P x m) ≠ 0) (hq : e (component s i a Q x m) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ e (component s i a (Path.scale P c * Q) x m) = 0 := by
  let f := e.comp (s.proj (ray i a m))
  obtain ⟨b,hb⟩ := reg f (π (specializeAt 1 Q) x)
  obtain ⟨u,hu⟩ := reg (f.comp (π (specializeAt 1 P))) x
  have h₁ (t : K) : (P.eval b).eval t = f (π (specializeAt t P * specializeAt 1 Q) x) := by
    rw [← specializeAt_eval,hb,map_mul,mul_apply_eq_comp]
  have h₂ (t : K) : (Q.eval u).eval t = f (π (specializeAt 1 P * specializeAt t Q) x) := by
    rw [← specializeAt_eval,hu,map_mul,mul_apply_eq_comp,LinearMap.comp_apply]
  have hn : (P.eval b).eval 0 ≠ 0 := by rw [h₁,h.center,one_mul];exact hq
  have hn' : (Q.eval u).eval 0 ≠ 0 := by rw [h₂,k.center,mul_one];exact hp
  obtain ⟨c,hc,he⟩ := reciprocal_root hn hn' hm (fun z => by
    rw [h₁,h₂,show f = _ from rfl,LinearMap.comp_apply,LinearMap.comp_apply,
      reciprocal s reg h k ha hx m z,map_smul,smul_eq_mul])
  refine ⟨c,hc,?_⟩
  rw [component,map_mul,scale_at,mul_one]
  exact (h₁ c).symm.trans he

end
end CharTwo.AffineGroup.Flag.Path.Scaled
