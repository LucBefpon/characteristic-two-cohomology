import PhaseTwo.ManuscriptLateBracket

/-! # Theorem 12.6, the quadratic on a root string

Only the opposite root line can contribute new terms. Indeed two
terms with opposite weights would give twice the starting weight
as a nonpositive multiple of the parameter root. The multiple is
even since an odd multiple would divide four and make the parameter
root twice a root. The only nonzero possibility is minus two.
-/
namespace PhaseTwo.ManuscriptLate.Metric.Frame
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.Rigidity
open CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {x y : G.lie} (M : Frame d)

include M in
theorem string_pair (ha : a ∈ d.signedRoots) (hy : F.T.Weight a y) (hy0 : y ≠ 0)
    (hx : F.T.Weight b x) (hx0 : x ≠ 0) (hb : b ≠ -a)
    {i j : ℕ} (h : b + (i : ℤ) • a + (b + (j : ℤ) • a) = 0) : i = 0 ∧ j = 0 := by
  have ha0 : a ≠ 0 := by
    rcases (d.mem_signedRoots a).mp ha with hp|hn
    · exact ((d.positive a).mp hp).1
    exact fun e => ((d.positive _).mp hn).1 (by rw [e,neg_zero])
  have he : (2 : ℤ) ∣ (i : ℤ) + j := by
    have hh : ((i : ℤ)+j) • a = (2 : ℤ) • (-b) := by
      rw [add_smul,two_zsmul,← neg_add]
      apply eq_neg_of_add_eq_zero_left
      exact (show _ = b + (i : ℤ) • a + (b + (j : ℤ) • a) by abel).trans h
    by_cases hb0 : b = 0
    · rw [hb0,neg_zero,smul_zero,← zero_smul ℤ a] at hh
      rw [smul_left_injective ℤ ha0 hh]
      exact dvd_zero _
    have hr := (d.mem_signedRoots b).mpr (M.rank.support b hb0 x hx0 hx)
    have ht := congrArg (fun v => Lattice.pair v (signedCoroot d b)) hh
    rw [smul_pair,smul_pair,neg_pair,pair_signedCoroot_self M.rank.support.signed hr] at ht
    let n := -(Lattice.pair a (signedCoroot d b))
    have hv : ((i : ℤ) + j) * n = 4 := by unfold n; rw [mul_neg,ht]; decide
    have hm : (i : ℤ) + j ≤ 4 := by
      have hn : 0 < n := pos_of_mul_pos_right (by rw [hv]; decide) (by omega)
      exact le_trans (le_mul_of_one_le_right (by omega) (by omega)) hv.le
    by_contra hodd
    have hor : (i : ℤ)+j = 1 ∨ (i : ℤ)+j = 3 := by omega
    rcases hor with hi|hi
    · rw [hi,one_smul] at hh
      have hw : F.T.Weight (((2 : ℕ) : ℤ) • (-b)) y := by
        rw [Nat.cast_ofNat,← hh]
        exact hy
      exact hy0 (signed_multiple_zero M.rank.support M.nd (signed_neg hr) 2 (by decide) hw)
    rw [hi] at hv
    omega
  obtain ⟨m,hm⟩ := he
  have hn : i+j = 2*m.toNat := by omega
  have hb' : b = (m.toNat : ℤ) • (-a) := by
    funext k
    have hk' := congrFun h k
    simp only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at hk' ⊢
    have he' : (i : ℤ) * a k + (j : ℤ) * a k = 2 * ((m.toNat : ℤ) * a k) := by
      rw [← add_mul,hm,← mul_assoc,Int.toNat_of_nonneg (by omega)]
    rw [mul_neg]
    omega
  by_cases hn' : m.toNat = 0
  · omega
  have hne : m.toNat ≠ 1 := fun e => hb (by rw [hb',e,Nat.cast_one,one_smul])
  have hh : -a ∈ d.signedRoots := by
    rw [d.mem_signedRoots,neg_neg]
    exact ((d.mem_signedRoots a).mp ha).symm
  exact (hx0 (signed_multiple_zero M.rank.support M.nd hh m.toNat (by omega)
    (by rwa [← hb']))).elim

theorem D_string (ha : a ∈ d.signedRoots) (q : F.Parameter a) (hq : q.vector ≠ 0)
    (hx : F.T.Weight b x) (hb : b ≠ -a) (u : K) :
    M.D (localAd (q.u u) x) (localAd (q.u u) x) = M.D x x := by
  by_cases hx0 : x = 0
  · rw [hx0,map_zero]
  obtain ⟨N,hN,he⟩ := q.expansion x
  have hz {i j : ℕ} (h : ¬ (i = 0 ∧ j = 0)) :
      M.D (u^i • q.term x i) (u^j • q.term x j) = 0 := by
    have ht := M.D_orth (fun e => h (M.string_pair ha q.vector_weight hq hx hx0 hb e))
      (q.term_weight hx i) (q.term_weight hx j)
    rw [map_smul,map_smul,LinearMap.smul_apply,ht,smul_zero,smul_zero]
  rw [he]
  simp only [map_sum,LinearMap.sum_apply]
  have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem 0 h0,Finset.sum_eq_single_of_mem 0 h0]
  · rw [pow_zero,one_smul,q.term_zero]
  · exact fun j _ hj => hz fun e => hj e.1
  intro i _ hi
  exact Finset.sum_eq_zero fun _ _ => hz fun e => hi e.2

include M in
theorem opposite_expansion (ha : a ∈ d.signedRoots) (q : F.Parameter a)
    (hx : F.T.Weight (-a) x) (h2 : q.term x 2 = q.vector) (u : K) :
    localAd (q.u u) x = x + u • G.model.ad x q.vector + u^2 • q.vector := by
  have hhi (n : ℕ) (hn : 2 < n) : q.term x n = 0 := by
    have hw := q.term_weight hx n
    have he : -a + (n : ℤ) • a = ((n-1 : ℕ) : ℤ) • a := by
      rw [show ((n-1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega,sub_smul,one_smul,
        sub_eq_add_neg,add_comm]
    rw [he] at hw
    exact signed_multiple_zero M.rank.support M.nd ha _ (by omega) hw
  rw [parameter_expansion_exact q x 2 hhi]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_smul,
    Parameter.term_zero,pow_one,Parameter.term_one,h2]

theorem D_weight (ha : a ≠ 0) (hx : F.T.Weight a x) : M.D x x = 0 := by
  apply M.D_orth _ hx hx
  intro h
  apply ha
  funext i
  have := congrFun h i
  simp only [Pi.add_apply,Pi.zero_apply] at this ⊢
  omega

theorem D_opposite (ha : a ∈ d.signedRoots) (q : F.Parameter a)
    (hx : F.T.Weight (-a) x) (h2 : q.term x 2 = q.vector)
    (he : M.B x q.vector = M.D (G.model.ad x q.vector) (G.model.ad x q.vector))
    (u : K) : M.D (localAd (q.u u) x) (localAd (q.u u) x) = M.D x x := by
  have h0 : a ≠ 0 := by
    rcases (d.mem_signedRoots a).mp ha with hp|hn
    · exact ((d.positive a).mp hp).1
    exact fun e => ((d.positive _).mp hn).1 (by rw [e,neg_zero])
  have hw : F.T.Weight 0 (G.model.ad x q.vector) := by
    simpa only [neg_add_cancel] using hx.ad q.vector_weight
  have h₁ := M.B_orth (show -a + 0 ≠ 0 by rw [add_zero]; exact neg_ne_zero.mpr h0) hx hw
  have h₂ := M.B_orth (show 0 + a ≠ 0 by rwa [zero_add]) hw q.vector_weight
  rw [M.opposite_expansion ha q hx h2 u,diagonal_add,diagonal_add,
    diagonal_smul,diagonal_smul,M.D_weight h0 q.vector_weight,mul_zero,add_zero]
  change _ + M.B (x + u • G.model.ad x q.vector) (u^2 • q.vector) = _
  simp only [← show M.B = cross M.D from rfl,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,h₁,h₂,he,mul_zero,add_zero]
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

end
end PhaseTwo.ManuscriptLate.Metric.Frame
