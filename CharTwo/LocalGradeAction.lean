import CharTwo.LocalLieWeight

/-!
# Rank-one identities in the five grades

In degree one the lowering commutator is injective on every weight
space, by applying the Weyl representative to a hypothetical kernel
vector. The degree-two term moving a bottom vector is its Weyl
translate, even when the toral coefficient vanishes.
-/

namespace CharTwo.AffineGroup.Flag.Data.Grade
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    {d : F.Data} {S : Finset F.P} {a b : F.P}
    (g : d.Grade S a) (r : d.Root a) {v f : G.lie}

include g

theorem plus_fixed (hb : b ∈ S) (hp : 0 < Lattice.pair b (d.coroot a))
    (hv : F.T.Weight b v) (t : K) : localAd (r.plus.u t) v = v := by
  apply r.plus.fixed_of_terms
  intro n hn
  by_contra he
  have h := (g.bounds ((spanRoots S).add_mem (root_in hb)
    ((spanRoots S).smul_mem (n : ℤ) (root_in g.high.1))) he (r.plus.term_weight hv n)).2
  rw [add_pair,smul_pair,g.two] at h
  omega

theorem minus_fixed (hf : F.T.Weight (-a) f) (t : K) : localAd (r.minus.u t) f = f := by
  apply r.minus.fixed_of_terms
  intro n hn
  by_contra he
  have ha := (spanRoots S).neg_mem (root_in g.high.1)
  have h := (g.bounds ((spanRoots S).add_mem ha
    ((spanRoots S).smul_mem (n : ℤ) ha)) he (r.minus.term_weight hf n)).1
  rw [add_pair,smul_pair,neg_pair,g.two] at h
  omega

theorem lower_injective (hb : b ∈ S) (hp : Lattice.pair b (d.coroot a) = 1)
    (hv : F.T.Weight b v) (hne : v ≠ 0) : G.model.ad v r.minus.vector ≠ 0 := by
  intro he
  have hm : localAd (r.minus.u 1) v = v := by
    apply r.minus.fixed_of_terms
    intro n hn
    by_cases h : n = 1
    · rw [h,r.minus.term_one,he]
    by_contra hnv
    have hs := (spanRoots S).neg_mem (root_in g.high.1)
    have h₀ := (g.bounds ((spanRoots S).add_mem (root_in hb)
      ((spanRoots S).smul_mem (n : ℤ) hs)) hnv (r.minus.term_weight hv n)).1
    rw [add_pair,smul_pair,neg_pair,g.two,hp] at h₀
    omega
  have hn : localAd r.n v = v := by
    have hf := g.plus_fixed r hb (by omega) hv 1
    rw [r.representative,localAd_mul,localAd_mul,hf,hm,hf]
  have hw := r.implements.adjoint hv
  rw [hn] at hw
  have hw' := hw.unique hv hne
  rw [reflection_apply,hp,one_smul] at hw'
  exact ((d.positive _).mp g.root).1 (sub_eq_self.mp hw')

theorem quadratic (hf : F.T.Weight (-a) f) (t : K) :
    localAd (r.plus.u t) f =
      f + t • r.plus.term f 1 + t^2 • r.plus.term f 2 := by
  obtain ⟨N,hN,he⟩ := r.plus.expansion_large f 3
  rw [he,← Finset.sum_subset (Finset.range_mono hN) (fun i _ hi => ?_)]
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_smul,
      r.plus.term_zero,pow_one]
  · have hi' := Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)
    have hz : r.plus.term f i = 0 := by
      by_contra hn
      have h := (g.bounds ((spanRoots S).add_mem ((spanRoots S).neg_mem (root_in g.high.1))
        ((spanRoots S).smul_mem (i : ℤ) (root_in g.high.1))) hn
        (r.plus.term_weight hf i)).2
      rw [add_pair,neg_pair,smul_pair,g.two] at h
      omega
    rw [hz,smul_zero]

omit g [Algebra.FiniteType K A] in
theorem toral_weight (hf : F.T.Weight (-a) f) : F.T.Weight 0 (r.plus.term f 1) := by
  have hw := r.plus.term_weight hf 1
  rw [Nat.cast_one,one_smul,neg_add_cancel] at hw
  exact hw

omit g [Algebra.FiniteType K A] in
theorem top_weight (hf : F.T.Weight (-a) f) : F.T.Weight a (r.plus.term f 2) := by
  have hw := r.plus.term_weight hf 2
  rw [show ((2:ℕ):ℤ) = 1+1 from rfl,add_smul,one_smul,neg_add_cancel_left] at hw
  exact hw

theorem top_term (hf : F.T.Weight (-a) f) :
    r.plus.term f 2 = localAd r.n f := by
  have hfix : localAd r.n (localAd (r.plus.u 1) f) = localAd (r.plus.u 1) f := by
    rw [r.representative,localAd_mul,localAd_mul,← localAd_mul (r.plus.u 1) (r.plus.u 1),
      ← r.plus.add,CharTwo.add_self_eq_zero,r.plus.zero,localAd_one,g.minus_fixed r hf]
  rw [g.quadratic r hf,one_smul,one_pow,one_smul,map_add,map_add] at hfix
  have hh := congrArg (d.weightProj a) hfix
  have hw := toral_weight r hf
  have hu := r.implements.adjoint hf
  have hv := r.implements.adjoint hw
  have hw' := top_weight r hf
  have hz := r.implements.adjoint hw'
  rw [map_neg,d.reflection_neg a g.root,neg_neg] at hu
  rw [map_zero] at hv
  rw [d.reflection_neg a g.root] at hz
  have ha0 := ((d.positive _).mp g.root).1
  have ha : a ≠ -a := by
    intro e
    have h := congrArg (fun x => Lattice.pair x (d.coroot a)) e
    rw [neg_pair,g.two] at h
    contradiction
  simp only [map_add,d.weightProj_same hu,d.weightProj_other ha0 hv,
    d.weightProj_other ha hz,d.weightProj_other ha hf,d.weightProj_other ha0 hw,
    d.weightProj_same hw',add_zero,zero_add] at hh
  exact hh.symm

theorem top_detect (hf : F.T.Weight (-a) f) (hfn : f ≠ 0) {s t : K}
    (h : d.weightProj a (localAd (r.plus.u s) f) =
      d.weightProj a (localAd (r.plus.u t) f)) : s = t := by
  have htop : r.plus.term f 2 ≠ 0 := by
    rw [g.top_term r hf]
    exact (localAdEquiv r.n).map_ne_zero_iff.mpr hfn
  have ha0 := ((d.positive _).mp g.root).1
  simp only [g.quadratic r hf,map_add,map_smul,d.weightProj_same (top_weight r hf),
    d.weightProj_other ha0 (toral_weight r hf),smul_zero,add_zero,add_right_inj] at h
  exact frobenius_inj K 2 (smul_left_injective K htop h)

end
end CharTwo.AffineGroup.Flag.Data.Grade
