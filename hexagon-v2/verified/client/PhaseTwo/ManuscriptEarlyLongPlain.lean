import PhaseTwo.ManuscriptEarlyLongWeights

/-! # Singletons and toral directions are closed under the square -/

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

theorem Frame.positive_difference (ha : a ∈ r.d.signedRoots) (hb : b ∈ r.d.signedRoots)
    (hne : a ≠ b) (hp : 0 < r.d.metric a b) : a-b ∈ r.d.signedRoots := by
  by_cases h : pair a (signedCoroot r.d b) = 1
  · have hr := signedReflection_mem_signedRoots r.signed hb ha
    rwa [signedReflection_apply,h,one_smul] at hr
  by_cases h' : pair b (signedCoroot r.d a) = 1
  · have hr := signed_neg (signedReflection_mem_signedRoots r.signed ha hb)
    rwa [signedReflection_apply,h',one_smul,neg_sub] at hr
  have h₁ := metric_pair_signed r.signed hb a
  have h₂ := metric_pair_signed r.signed ha b
  rw [r.d.metric_symm b a] at h₂
  have h₃ : 2 ≤ pair a (signedCoroot r.d b) := by
    have := pos_of_mul_pos_left (show 0 < pair a (signedCoroot r.d b) * r.d.metric b b by omega)
      (r.d.metric_nonneg b)
    omega
  have h₄ : 2 ≤ pair b (signedCoroot r.d a) := by
    have := pos_of_mul_pos_left (show 0 < pair b (signedCoroot r.d a) * r.d.metric a a by omega)
      (r.d.metric_nonneg a)
    omega
  have hm := mul_le_mul_of_nonneg_right h₃ (r.d.metric_nonneg b)
  have hn := mul_le_mul_of_nonneg_right h₄ (r.d.metric_nonneg a)
  have hd := r.d.metric_pos (sub_ne_zero.mpr hne)
  rw [r.d.metric_sub,metric_sub_right,metric_sub_right,r.d.metric_symm b a] at hd
  omega

theorem Frame.plain_negative (ha : r.plain a) (ha' : a ∈ r.d.signedRoots)
    (hb : r.plain b) (hb' : b ∈ r.d.signedRoots) (h : r.mid i (a+b)) :
    r.d.metric (a+b+i.val) a ≤ 0 := by
  by_contra! hp
  have hne : a+b+i.val ≠ a := by
    intro he
    have he' := congrArg (fun c => pair c (r.d.coroot i.val)) he
    rw [add_pair,r.mid_pair h,r.two,r.fixed_pair ha.1] at he'
    contradiction
  have hh := r.positive_difference h.2 ha' hne hp
  rw [add_assoc,add_sub_cancel_left] at hh
  exact hb.2 i ⟨Finset.mem_filter.mpr ⟨hb',hb.1⟩,hh⟩

theorem Frame.plain_add (ha : r.plain a) (ha' : a ∈ r.d.signedRoots)
    (hb : r.plain b) (hb' : b ∈ r.d.signedRoots) : r.plain (a+b) := by
  refine ⟨by rw [map_add,ha.1,hb.1],fun i h => ?_⟩
  have h₁ := r.plain_negative ha ha' hb hb' h
  have h₂ := r.plain_negative hb hb' ha ha' (i := i) (by rwa [add_comm])
  rw [add_comm b a] at h₂
  have h₃ := r.d.metric_pair (r.hc.sub i.property) (a+b)
  rw [r.mid_pair h,zero_mul,r.d.metric_symm] at h₃
  have h₄ : r.d.metric (a+b+i.val) (a+b) ≤ 0 := by
    rw [metric_add_right]
    omega
  rw [r.d.metric_add] at h₄
  have h₅ := signedRoot_metric_pos (r.mid_signed h)
  omega

theorem Frame.plain_ad (hx : x ∈ r.Plain) (hy : y ∈ r.Plain) : G.model.ad x y ∈ r.Plain := by
  refine r.band_ad hx hy fun a ha b hb u v hu hv hu' hv' =>
    r.in_band ?_ (hu.ad hv)
  by_cases ha' : a = 0
  · rwa [ha',zero_add]
  by_cases hb' : b = 0
  · rwa [hb',add_zero]
  exact r.plain_add ha (r.signed_of ha' hu hu') hb (r.signed_of hb' hv hv')

theorem Frame.plain_square (hx : x ∈ r.Plain) : G.rsq x ∈ r.Plain := by
  refine r.band_square hx (fun _ hu _ hv => r.plain_ad hu hv) (fun a _ v hv _ => ?_)
  by_cases ha : a = 0
  · subst a
    exact r.toral_plain (r.F.T.tangent_sq (r.rank.central v hv))
  rw [r.root_square ha hv]
  exact Submodule.zero_mem _

end
end PhaseTwo.Manuscript.Long
