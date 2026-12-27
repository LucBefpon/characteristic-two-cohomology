import PhaseTwo.ACDegree

/-! # Polynomial degree of matrix coefficients along a dilating arc -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

variable {f : A} {m : ℕ}

theorem reciprocal_orbit (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (hf : f ∈ d.inducedSpace lam) (hm : d.degree lam ≤ m) (h : G.Point K) :
    ∃ q : K[X], ∀ z : Kˣ,
      h.eval (G.regularL (F.T.τ (cocharacter d.η z))⁻¹ f) =
        (↑(z^(m : ℤ)) : K) * q.eval (↑(z⁻¹) : K) := by
  let S := d.regular_split
  have aux (i : F.P) : ∃ q : K[X], ∀ z : Kˣ,
      h.eval (G.regularL (F.T.τ (cocharacter d.η z))⁻¹ (S.proj i f)) =
        (↑(z^(m : ℤ)) : K) * q.eval (↑(z⁻¹) : K) := by
    by_cases hn : S.proj i f = 0
    · exact ⟨0,fun z => by rw [hn,map_zero,map_zero,eval_zero,mul_zero]⟩
    have hs := S.proj_mem (fun t _ => d.inducedSpace_stable lam t) hf i
    have he : EtaWeight d (d.degree i) (S.proj i f) :=
      cocharacter_eig d (S.weight_proj i f) d.η
    have hj := (eta_bounds red hi hs hn he).1
    refine ⟨X^((m : ℤ)+d.degree i).toNat * C (h.eval (S.proj i f)),fun z => ?_⟩
    rw [he.inv,map_smul,smul_eq_mul,eval_mul,eval_pow,eval_X,eval_C,← mul_assoc,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      inv_zpow, ← Units.val_mul, ← zpow_sub]
    rw [show (m : ℤ) - (m + d.degree i) = -d.degree i by omega]
  choose q hq using aux
  refine ⟨∑ i ∈ S.support f, q i,fun z => ?_⟩
  conv_lhs => rw [← S.sum_proj f, map_sum,map_sum]
  rw [eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hq i z

theorem weight_width (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (hf : f ∈ d.inducedSpace lam) (hm : d.degree lam ≤ m)
    {j : ℤ} (he : EtaWeight d j f) {c : G.Arc K} (hc : c.Dilates d) (h : G.Point K) :
    (c.family (G.regularR h f)).natDegree ≤ m := by
  by_cases hn : f = 0
  · rw [hn,map_zero,map_zero,natDegree_zero]; exact Nat.zero_le _
  let u := (c.specialize 1)⁻¹
  let P := (c.family (G.regularR h f)).comp (X^2)
  have hd : P.natDegree = (c.family (G.regularR h f)).natDegree * 2 := by
    unfold P
    rw [natDegree_comp, natDegree_X_pow]
  by_cases hp : P = 0
  · rw [hp,natDegree_zero] at hd; omega
  obtain ⟨q,hq⟩ := reciprocal_orbit red hi (d.inducedSpace_stable lam u f hf) hm h
  have hh : ∀ z : Kˣ, P.eval (z : K) =
      (↑(z ^ (j+m)) : K) * q.eval (↑(z⁻¹) : K) := by
    intro z
    let t := F.T.τ (cocharacter d.η z)
    have hy : c.specialize ((z : K)^2) = t⁻¹ * c.specialize 1 * t := by
      simpa only [mul_one] using (hc z 1).symm
    have hv : G.regularL t⁻¹ (G.regularL u (G.regularL t f)) =
        G.regularL (c.specialize ((z : K)^2))⁻¹ f := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
        hy, mul_inv_rev, mul_inv_rev,inv_inv,mul_assoc]
    have hx : (c.specialize ((z : K)^2) * h).eval f =
        h.eval (G.regularL t⁻¹ (G.regularL u (G.regularL t f))) := by
      rw [hv, ← G.regular_apply _ h, G.regular_left, inv_inv]
      rfl
    unfold P
    rw [eval_comp,eval_pow,eval_X,← Arc.specialize_eval,← G.regular_apply,G.regular_right,
      G.regular_apply,hx,he z,map_smul,map_smul,map_smul,smul_eq_mul,hq,zpow_add,
      Units.val_mul,mul_assoc]
  have ht := poly_reciprocal_degree hp hh
  have hj := (eta_bounds red hi hf hn he).2
  omega

theorem induced_width (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (hf : f ∈ d.inducedSpace lam) (hm : d.degree lam ≤ m)
    {c : G.Arc K} (hc : c.Dilates d) (h : G.Point K) :
    (c.family (G.regularR h f)).natDegree ≤ m := by
  let S := d.regular_split
  rw [← S.sum_proj f,map_sum,map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact weight_width red hi (S.proj_mem (fun t _ => d.inducedSpace_stable lam t) hf i)
    hm (j := d.degree i) (cocharacter_eig d (S.weight_proj i f) d.η) hc h

theorem minor_width (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (hf : F.Minor lam f) (hm : d.degree lam ≤ m)
    {c : G.Arc K} (hc : c.Dilates d) (g h : G.Point K) :
    (c.family (shift f g h)).natDegree ≤ m := by
  have he : G.regularL g⁻¹ (G.regularR h f) = G.regularR h (G.regularL g⁻¹ f) := by
    apply G.separating_of_smooth red.smooth
    intro v
    rw [← G.regular_apply, ← G.regular_apply _ v, G.regular_left, G.regular_right,
      G.regular_right,G.regular_left,mul_assoc]
  rw [shift,he]
  exact induced_width red hi (d.inducedSpace_stable lam g⁻¹ f
    (hf.induced (G.separating_of_smooth red.smooth))) hm hc h

end
end CharTwo.PhaseTwo.AC
