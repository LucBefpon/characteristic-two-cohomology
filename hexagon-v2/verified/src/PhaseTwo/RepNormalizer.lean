import PhaseTwo.RepMinimum

/-!
# Every involution has a representative in the torus normalizer

Start with a minimizing point n b and conjugate by the longest element.
The new Borel factor is negative. Applying the involution to a regular
highest vector, in reverse order, bounds all its weights above by the
minimum height already obtained. Hence its image is a pure weight. The
detector for the positive Borel puts the negative Borel factor in the
torus. This argument uses no orbit classification or dimension formula.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem opposite_minimal (red : G.Reductive)
    {x : A} (hx : x ≠ 0) (hh : d.weights.Highest G.regularL d.rootSum x)
    {n b : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (hi : F.Implements n⁻¹ w.toLinearMap)
    (hb : b ∈ F.minus) (hinv : (n * b)⁻¹ = n * b)
    (hl : ∀ i, LowestAt d (G.regularL (n * b) x) i → d.height (w d.rootSum) ≤ d.height i) :
    b ∈ F.T.τ.range := by
  have he : G.regularL (n * b) x = G.regularL b⁻¹ (G.regularL n⁻¹ x) := by
    conv_lhs => rw [← hinv,mul_inv_rev,map_mul,mul_apply_eq_comp]
  have hu (j) (hj : d.height (w d.rootSum) < d.height j) :
      d.regular_split.proj j (G.regularL (n * b) x) = 0 := by
    rw [he]
    exact minus_bound red (hi.weight hh.1) (F.minus.inv_mem hb) j hj
  obtain ⟨p,hp,m,v,hm,q,hq,he'⟩ := bruhat red F d (n * b)
  have hlow := cell_lowest red hx hh hp hm hq
  rw [← he'] at hlow
  have hle := hl _ hlow
  have hpure := hlow.pure (fun j hj => hu j (hle.trans_lt hj))
  have hw : v d.rootSum = w d.rootSum := by
    by_contra hne
    let s := d.orderSectionData red
    have hb' := F.minus.inv_mem hb
    rw [(d.halves red).2] at hb'
    obtain ⟨t,ht,u,hu',he''⟩ := F.T.half_mem.mp hb'
    have hm' : u ∈ F.Uminus := by rw [(d.radicals red).2]; exact hu'
    have ha := s.big.down u hm' _ _ (hi.weight hh.1) _ hle
    change d.regular_split.proj (v d.rootSum)
      (G.regularL u (G.regularL n⁻¹ x) - G.regularL n⁻¹ x) = 0 at ha
    rw [map_sub,sub_eq_zero,d.regular_split.proj_other hne (hi.weight hh.1)] at ha
    apply hlow.1
    rw [he,← he'',map_mul,mul_apply_eq_comp,d.regular_split.torus_proj ht,ha,smul_zero]
  rw [hw] at hpure
  have hact := hn.inv_equiv.weight hpure
  change G.regularL n⁻¹ (G.regularL (n * b) x) ∈
    d.weights.eig G.regularL (w.symm (w d.rootSum)) at hact
  rw [w.symm_apply_apply,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_left] at hact
  rw [← F.T.half_intersection d.twiceRho,← (d.halves red).1,← (d.halves red).2]
  exact ⟨highest_detects_plus red hx hh hact,hb⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem implements_mul_torus {n t : G.Point K} {w : Module.End ℤ F.P}
    (hn : F.Implements n w) (ht : t ∈ F.T.τ.range) : F.Implements (n * t) w := by
  obtain ⟨s,rfl⟩ := ht
  have hs : F.Implements (F.T.τ s) 1 := by
    intro u
    refine ⟨u,?_,fun i => rfl⟩
    rw [← map_inv,← map_mul,← map_mul,mul_comm s⁻¹,mul_assoc,inv_mul_cancel,mul_one]
  simpa only [mul_one] using hn.mul hs


def MinimalHeight (d : F.Data) (y : G.Point K) (w : F.P ≃ₗ[ℤ] F.P) (x : A) : Prop :=
  ∀ z, IsConj y z → ∀ i, LowestAt d (G.regularL z x) i →
    d.height (w d.rootSum) ≤ d.height i

theorem minimal_factor_torus (red : G.Reductive) {y n b : G.Point K} (hy : y⁻¹ = y)
    {x : A} (hx : x ≠ 0) (hh : d.weights.Highest G.regularL d.rootSum x)
    {w : F.P ≃ₗ[ℤ] F.P} (hb : b ∈ F.plus) (hc : IsConj y (n * b))
    (hn : F.Implements n w.toLinearMap) (hl : MinimalHeight d y w x) : b ∈ F.T.τ.range := by
  have hi := inverse_action red d hn hb (conjugate_inv hy hc)
  let q := d.orderSectionData red
  let r := q.representative
  let z := r.n * n * r.n
  let t := r.n * b * r.n
  let v := (d.w₀.trans w).trans d.w₀
  have hr : F.Implements r.n d.w₀.toLinearMap := r.acts
  have hz : F.Implements z v.toLinearMap := by
    unfold z
    rw [mul_assoc]
    exact hr.mul (hn.mul hr)
  have hz' : F.Implements z⁻¹ v.toLinearMap := by
    unfold z
    rw [mul_inv_rev,mul_inv_rev,r.inv]
    exact hr.mul (hi.mul hr)
  have ht : t ∈ F.minus := by
    have h := (r.opposite b).mp hb
    rwa [r.inv] at h
  have hconj : IsConj y (z * t) := by
    refine hc.trans (isConj_iff.mpr ⟨r.n,?_⟩)
    have hsq (a : G.Point K) : r.n * (r.n * a) = a := by
      conv_lhs => lhs; rw [← r.inv]
      exact inv_mul_cancel_left _ _
    simp only [z,t,r.inv,mul_assoc,hsq]
  have hval : d.height (v d.rootSum) = d.height (w d.rootSum) := by
    have he : d.w₀ d.rootSum = -d.rootSum := by
      have h := congrArg Neg.neg q.opposes.sum_fixed
      rw [neg_neg] at h
      exact h.symm
    change d.height (d.w₀ (w (d.w₀ d.rootSum))) = _
    rw [q.opposes.reverses r,he,map_neg,height,neg_pair,neg_neg]
    rfl
  have htor := opposite_minimal red hx hh hz hz' ht (conjugate_inv hy hconj)
    (fun i hi => hval.trans_le (hl _ hconj i hi))
  have hm := r.torus (F.T.τ.range.inv_mem htor)
  rw [inv_inv] at hm
  have hsq (a : G.Point K) : r.n * (r.n * a) = a := by
    conv_lhs => lhs; rw [← r.inv]
    exact inv_mul_cancel_left _ _
  have hsq' : r.n * r.n = 1 := by
    conv_lhs => lhs; rw [← r.inv]
    exact inv_mul_cancel _
  simpa only [t,mul_assoc,hsq,hsq',mul_one] using hm

theorem minimal_normalizer (red : G.Reductive) (y : G.Point K) (hy : y⁻¹ = y)
    {x : A} (hx : x ≠ 0) (hh : d.weights.Highest G.regularL d.rootSum x) :
    ∃ z : G.Point K, IsConj y z ∧ ∃ w : F.P ≃ₗ[ℤ] F.P,
      F.Implements z w.toLinearMap ∧ MinimalHeight d z w x := by
  obtain ⟨n,b,hb,hc,w,hn,hl⟩ := minimum_cell red y hx hh
  have ht := minimal_factor_torus red hy hx hh hb hc hn hl
  exact ⟨_,hc,w,implements_mul_torus hn ht,fun z hz => hl z (hc.trans hz)⟩

theorem conjugate_normalizer (red : G.Reductive) (d : F.Data)
    (y : G.Point K) (hy : y⁻¹ = y) :
    ∃ z : G.Point K, IsConj y z ∧ ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements z w.toLinearMap := by
  obtain ⟨x,hx,hh⟩ := exists_highest red d
  obtain ⟨z,hz,w,hw,_⟩ := minimal_normalizer red y hy hx hh
  exact ⟨z,hz,w,hw⟩

end PhaseTwo.Rep
