import PhaseTwo.RootVector

/-! # The higher coefficients of a torus-scaled curve as eigenfunctionals -/
namespace PhaseTwo.RootField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {P : G.Point K[X]} {a : F.P}

theorem higher_weight_zero [Infinite K] (hs : d.RootSupport) (hr : d.NoDouble)
    (ha : a ∈ d.signedRoots) {n : ℕ} (hn : 2 ≤ n) {v : G.lie}
    (hw : F.T.Weight ((n : ℤ) • a) v) : v = 0 := by
  rcases (d.mem_signedRoots _).mp ha with h₁|h₂
  · exact hs.multiple hr h₁ _ hn _ hw
  obtain ⟨g,hg⟩ := d.reflection_normalizes _ h₂
  have hh := Implements.adjoint hg hw
  have hneg : d.rootReflection (-a) a = -a := by
    have hu := d.reflection_neg _ h₂
    rw [map_neg,neg_neg] at hu
    rw [← neg_neg (d.rootReflection (-a) a),hu]
  rw [map_smul,hneg] at hh
  apply (localAdEquiv g).map_eq_zero_iff.mp
  exact hs.multiple hr h₂ _ hn _ hh

variable [Infinite K] (h : Path.Scaled F a P)
include h

theorem coefficient_conjugate (n : ℕ) (t : TorusPoints K F.rank) (x : A) :
    (P.eval ((conjugate (F.T.τ t)⁻¹).pull x)).coeff n =
      (character ((n : ℤ) • a) t : K) * (P.eval x).coeff n := by
  let g := F.T.τ t
  have he : P.eval ((conjugate g⁻¹).pull x) = (P.eval x).comp (C (character a t : K) * X) := by
    apply Polynomial.funext
    intro u
    rw [eval_comp,eval_mul,eval_C,eval_X,← Point.specializeAt_eval,← Point.specializeAt_eval]
    change ((conjugate g⁻¹).point (Point.specializeAt u P)).eval x = _
    rw [conjugate_point]
    change (g⁻¹⁻¹ * Point.specializeAt u P * g⁻¹).eval x = _
    rw [inv_inv]
    exact congrArg (fun v : G.Point K => v.eval x) (h.scaling t u)
  rw [he,comp_C_mul_X_coeff,character_smul,zpow_natCast,Units.val_pow_eq_pow_val,mul_comm]

theorem coefficient_off (d : F.Data) (n : ℕ) {b : F.P} (hne : b ≠ -((n : ℤ) • a))
    {x : A} (hx : x ∈ d.weight G.conjugation.rep b) : (P.eval x).coeff n = 0 := by
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  have hp := (d.weights.mem_eig _).mp hx (F.T.τ t) ⟨t,rfl⟩
  change G.conjugation.rep.onPoints (F.T.τ t) x = F.T.χ b (F.T.τ t) • x at hp
  rw [AlgebraAction.act_rep,G.conjugation_act,F.T.χ_apply] at hp
  have he := coefficient_conjugate h n t⁻¹ x
  rw [map_inv,inv_inv,hp,map_smul,AddMonoidAlgebra.coeff_smul_apply,character_inv,
    ← character_neg] at he
  by_contra hn
  exact ht (Units.ext (mul_right_cancel₀ hn he))

theorem coefficient_proj (d : F.Data) (n : ℕ) (x : A) :
    (P.eval ((d.split G.conjugation.rep).proj (-((n : ℤ) • a)) x)).coeff n = (P.eval x).coeff n := by
  let s := d.split G.conjugation.rep
  rw [← s.sum_proj x,map_sum,map_sum,map_sum,finsetSum_coeff,finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases he : b = -((n : ℤ) • a)
  · rw [← he,s.proj_same (s.weight_proj b x)]
  rw [s.proj_other (Ne.symm he) (s.weight_proj b x),map_zero,coeff_zero,
    coefficient_off h d n he (s.weight_proj b x)]

end
end PhaseTwo.RootField

