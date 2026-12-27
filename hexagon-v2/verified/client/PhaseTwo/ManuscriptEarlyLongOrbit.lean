import PhaseTwo.ManuscriptEarlyLongWeights

/-! # Coordinates of the orbit differential -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open CharTwo.Lattice
variable {a : r.F.P} {i j : r.I} {x : G.lie} {k : ℤ}

theorem Frame.orbit_coord (a : r.F.P) (x : G.lie) :
    r.d.weightProj a (G.model.ad r.y x) =
      ∑ i : r.I, G.model.ad (r.low i) (r.d.weightProj (a+i.val) x) := by
  rw [r.y_eq,G.model.ad_symm,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [G.model.ad_symm,← r.d.weightProj_ad (r.low_weight i),add_comm (-i.val),
    add_neg_cancel_right]

theorem Frame.excluded (ha : r.profile i k a) (hk : k = 2 ∨ k = -2) (hij : i ≠ j)
    (x : G.lie) : r.d.weightProj (a+j.val) x = 0 := by
  by_contra hn
  refine r.exclusive (r.d.weightProj_weight _ _) hn hij ?_ (.inl ?_)
  · rw [add_pair,ha.1,r.orth (Ne.symm hij),add_zero]
    exact hk
  · rw [add_pair,ha.2 _ hij,r.two,zero_add]

theorem Frame.orbit_end (ha : r.profile i k a) (hk : k = 2 ∨ k = -2) (x : G.lie) :
    r.d.weightProj a (G.model.ad r.y x) =
      G.model.ad (r.low i) (r.d.weightProj (a+i.val) x) := by
  rw [r.orbit_coord,Finset.sum_eq_single i]
  · exact fun _ _ hj => by rw [r.excluded ha hk (Ne.symm hj),map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem Frame.orbit_high (i : r.I) (x : G.lie) :
    r.d.weightProj i.val (G.model.ad r.y x) = 0 := by
  have hz : r.d.weightProj (i.val+i.val) x = 0 := by
    by_contra hn
    have h := r.bound (r.d.weightProj_weight _ _) hn i
    rw [add_pair,r.two] at h
    omega
  rw [r.orbit_end (r.high_profile i) (.inl rfl),hz,map_zero]

theorem Frame.orbit_low (i : r.I) (x : G.lie) :
    r.d.weightProj (-i.val) (G.model.ad r.y x) =
      r.F.T.dChar i.val (r.d.weightProj 0 x) • r.low i := by
  have ht := r.rank.central _ (r.d.weightProj_weight 0 x)
  rw [r.orbit_end (r.low_profile i) (.inr rfl),neg_add_cancel,G.model.ad_symm,
    r.F.T.tangent_ad ht (r.low_weight i),r.F.T.dChar_neg ht,
    neg_eq_of_add_eq_zero_left (twice K _)]

theorem Frame.orbit_shift (ha : r.shift i a) (x : G.lie) :
    r.d.weightProj a (G.model.ad r.y x) = 0 := by
  rw [r.orbit_end ha.1 (.inr rfl)]
  by_cases hn : r.d.weightProj (a+i.val) x = 0
  · rw [hn,map_zero]
  have hne : a+i.val ≠ 0 := fun h => ha.2 (eq_neg_of_add_eq_zero_left h)
  apply r.perp (r.low_signed i) (r.signed_of hne (r.d.weightProj_weight _ _) hn) _
    (r.low_weight i) (r.d.weightProj_weight _ _)
  rw [signedCoroot_neg r.signed (r.high_signed i),
    signedCoroot_of_mem_roots r.d (r.hc.sub i.property),pair_neg,add_pair,ha.1.1,r.two]
  decide

end
end PhaseTwo.Manuscript.Long
