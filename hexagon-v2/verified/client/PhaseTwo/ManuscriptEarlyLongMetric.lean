import PhaseTwo.ManuscriptEarlyLongWeights

/-! # Coroot congruence at a middle line -/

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
variable {a b : r.F.P} {i : r.I}

omit [Algebra.FiniteType K A] in
theorem Frame.mid_neg (h : r.mid i a) : r.mid i (-a) := by
  refine ⟨Finset.mem_filter.mpr ⟨signed_neg (r.mid_signed h),?_⟩,?_⟩
  · rw [map_neg,r.mid_fixed h]
  · have hn := signed_neg (r.bottom_signed h)
    rwa [neg_sub,sub_eq_add_neg,add_comm] at hn

theorem Frame.mid_metric (h : r.mid i a) :
    r.d.metric a a = r.d.metric i.val i.val ∧
      r.d.metric (a+i.val) (a+i.val) = 2 * r.d.metric i.val i.val := by
  have hp : pair (a+i.val) (r.d.coroot i.val) = 2 := by
    rw [add_pair,r.mid_pair h,r.two,zero_add]
  have hn : a+i.val ≠ -i.val := by
    intro e
    rw [e,neg_pair,r.two] at hp
    contradiction
  have he := (cascade_pair_two_metric r.signed r.nd r.hc h.2 i.property
    (fun e => r.mid_ne h (add_eq_right.mp e)) hn (.inl hp)).1
  refine ⟨?_,he⟩
  have hm := r.d.metric_pair (r.hc.sub i.property) a
  rw [r.mid_pair h,zero_mul] at hm
  rw [r.d.index_metric_add,metric_add_right,metric_add_right,r.d.metric_symm i.val a] at he
  omega

theorem Frame.mid_twice (h : r.mid i a) (b : r.F.P) :
    pair b (signedCoroot r.d a) + pair b (r.d.coroot i.val) =
      2 * pair b (signedCoroot r.d (a+i.val)) := by
  obtain ⟨ha,hc⟩ := r.mid_metric h
  have h₁ := metric_pair_signed r.signed (r.mid_signed h) b
  have h₂ := metric_pair_signed r.signed h.2 b
  rw [ha] at h₁
  rw [hc,metric_add_right] at h₂
  apply mul_right_cancel₀ (signedRoot_metric_pos (r.high_signed i)).ne'
  rw [add_mul,h₁,r.d.metric_pair (r.hc.sub i.property),mul_comm 2 (pair _ _),mul_assoc,h₂]
  omega

theorem Frame.mid_perp (ha : r.mid i a) (hb : r.mid i b) (hne : a ≠ b) (hneg : a ≠ -b) :
    pair b (signedCoroot r.d a) = 0 := by
  have he {x y : r.F.P} (h : r.mid i x) (h' : r.mid i y) :
      Even (pair x (signedCoroot r.d y)) := by
    have hh := r.mid_twice h' x
    rw [r.mid_pair h,add_zero,two_mul] at hh
    exact ⟨_,hh⟩
  exact (pair_eq_zero_of_even_pairings r.signed r.nd (r.mid_signed ha)
    (r.mid_signed hb) hne hneg (he ha hb) (he hb ha)).2

theorem Frame.same_axis (h : r.mid i a) (ha : a ∈ r.d.roots) :
    (r.p.root a ha).corootTangent = r.axis i := by
  apply sub_eq_zero.mp
  apply r.F.T.dChar_detect (r.T.sub_mem (r.p.root a ha).coroot_mem (r.root i).coroot_mem)
  intro b
  have he := congrArg (fun z : ℤ => (z : K)) (r.mid_twice h b)
  rw [signedCoroot_of_mem_roots r.d ha,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    CharTwo.two_eq_zero,zero_mul] at he
  rw [map_sub,Root.coroot_pair,(r.root i).coroot_pair,sub_eq_add_neg,
    neg_eq_of_add_eq_zero_left (twice K _)]
  exact he

end
end PhaseTwo.Manuscript.Long
