import PhaseTwo.ManuscriptEarlyLongShift
import PhaseTwo.ManuscriptEarlyLongPlain

/-! # Commutation and equivariance for the cascade block -/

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
variable {a b : r.F.P} {x y : G.lie} {i : r.I}

theorem Frame.plain_lower (hx : x ∈ r.Plain) (hy : y ∈ r.Lower i) :
    G.model.ad x y ∈ r.Lower i := by
  refine r.band_ad hx hy fun a ha b hb u v hu hv hu' hv' =>
    r.in_band ?_ (hu.ad hv)
  constructor
  · constructor
    · rw [add_pair,r.fixed_pair ha.1,zero_add,hb.1.1]
    intro j hj
    rw [add_pair,r.fixed_pair ha.1,zero_add,hb.1.2 j hj]
  intro h
  have hz : a ≠ 0 := by rintro rfl; rw [zero_add] at h; exact hb.2 h
  have hp : a + i.val = -b := by
    rw [eq_neg_iff_add_eq_zero,add_right_comm,h,neg_add_cancel]
  exact ha.2 i ⟨Finset.mem_filter.mpr ⟨r.signed_of hz hu hu',ha.1⟩,
    hp.symm ▸ signed_neg (r.signed_of (r.shift_ne hb) hv hv')⟩

variable [Algebra.FiniteType K B]

theorem Frame.V_high (hx : x ∈ r.V) (i : r.I) : G.model.ad x (r.high i) = 0 := by
  rw [G.model.ad_symm]
  change x ∈ (G.model.ad (r.high i)).ker
  refine r.V_test (fun a ha v hmem hv hn => ?_) hx
  rw [LinearMap.mem_ker]
  by_cases ha' : a = 0
  · subst a
    have ht := r.rank.central v hv
    rw [G.model.ad_symm,r.F.T.tangent_ad ht (r.high_weight i),
      r.anti_zero hmem ht _ (r.w_neg i),zero_smul]
  exact r.perp (r.high_signed i) (r.signed_of ha' hv hn)
    (by rw [signedCoroot_of_mem_roots r.d (r.hc.sub i.property),r.fixed_pair ha])
    (r.high_weight i) hv

theorem Frame.V_low (hx : x ∈ r.V) (i : r.I) : G.model.ad x (r.low i) = 0 := by
  rw [G.model.ad_symm]
  change x ∈ (G.model.ad (r.low i)).ker
  refine r.V_test (fun a ha v hmem hv hn => ?_) hx
  rw [LinearMap.mem_ker]
  by_cases ha' : a = 0
  · subst a
    have ht := r.rank.central v hv
    rw [G.model.ad_symm,r.F.T.tangent_ad ht (r.low_weight i),
      r.F.T.dChar_neg ht,r.anti_zero hmem ht _ (r.w_neg i),neg_zero,zero_smul]
  exact r.perp (r.low_signed i) (r.signed_of ha' hv hn)
    (by rw [signedCoroot_neg r.signed (r.high_signed i),
      signedCoroot_of_mem_roots r.d (r.hc.sub i.property),pair_neg,r.fixed_pair ha,neg_zero])
    (r.low_weight i) hv

theorem Frame.V_axis (hx : x ∈ r.V) (i : r.I) : G.model.ad x (r.axis i) = 0 := by
  rw [← r.axis_eq,G.model.ad_ad,r.V_low hx,r.V_high hx,map_zero,G.model.ad_symm,map_zero,add_zero]

theorem Frame.V_raise (hx : x ∈ r.V) (i : r.I) (y : G.lie) :
    G.model.ad x (G.model.ad (r.high i) y) =
      G.model.ad (r.high i) (G.model.ad x y) := by
  rw [G.model.ad_ad,r.V_high hx,G.model.ad_symm 0,map_zero,zero_add]

end
end PhaseTwo.Manuscript.Long
