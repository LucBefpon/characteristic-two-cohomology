import PhaseTwo.ManuscriptEarlyLongWeights

/-! # The lowering isomorphism on the middle lines -/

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
variable {a : r.F.P} {i : r.I} {x y : G.lie}

omit [Algebra.FiniteType K A] in
theorem Frame.shift_ne (h : r.shift i a) : a ≠ 0 := by
  intro ha
  have he := h.1.1
  rw [ha,zero_pair] at he
  contradiction

theorem Frame.raise_ne (h : r.shift i a) (hw : r.F.T.Weight a x) (hn : x ≠ 0) :
    G.model.ad (r.high i) x ≠ 0 := by
  apply (r.arrow (r.high_signed i) (r.signed_of (r.shift_ne h) hw hn)
    (r.high_weight i) hw (r.high_ne i) hn).2 _ h.2
  rw [signedCoroot_of_mem_roots r.d (r.hc.sub i.property),h.1.1]

theorem Frame.raise_mid (h : r.shift i a) (hw : r.F.T.Weight a x) (hn : x ≠ 0) :
    r.mid i (i.val+a) := by
  refine ⟨Finset.mem_filter.mpr ⟨?_,r.shift_fixed h⟩,r.shift_top h
    (r.signed_of (r.shift_ne h) hw hn)⟩
  apply r.signed_of _ ((r.high_weight i).ad hw) (r.raise_ne h hw hn)
  intro he
  exact h.2 (eq_neg_of_add_eq_zero_right he)

theorem Frame.raise_mem (hx : x ∈ r.Lower i) : G.model.ad (r.high i) x ∈ r.Middle i := by
  change x ∈ (r.Middle i).comap (G.model.ad (r.high i))
  refine r.test (U := (r.Middle i).comap (G.model.ad (r.high i))) (fun _ ha _ hw hn => ?_) hx
  exact r.in_band (r.raise_mid ha hw hn) ((r.high_weight i).ad hw)

theorem Frame.raise_inj (hx : x ∈ r.Lower i) (he : G.model.ad (r.high i) x = 0) : x = 0 := by
  apply r.d.weightProj_induction ⊥
  intro a
  by_cases ha : r.shift i a
  · by_contra hn
    exact r.raise_ne ha (r.d.weightProj_weight a x) hn
      (r.d.weightProj_kernel (r.high_weight i) he a)
  exact hx a ha

def Frame.raiseMap (i : r.I) : r.Lower i →ₗ[K] G.lie :=
  (G.model.ad (r.high i)).comp (r.Lower i).subtype

theorem Frame.raise_surj (i : r.I) : r.Middle i ≤ (r.raiseMap i).range := by
  refine r.test (fun a ha v hv _ => ?_)
  let u := rootVec r.p (a-i.val)
  have hu : r.F.T.Weight (a-i.val) u := rootVec_weight r.signed r.p (r.bottom_signed ha)
  have hn : u ≠ 0 := rootVec_ne r.spaces (r.bottom_signed ha)
  have hn' := r.raise_ne (r.bottom_shift ha) hu hn
  have hw := (r.high_weight i).ad hu
  rw [add_comm,sub_add_cancel] at hw
  obtain ⟨c,rfl⟩ := r.same_line (r.mid_ne ha) hw hn' hv
  exact Submodule.smul_mem _ c (show G.model.ad (r.high i) u ∈ (r.raiseMap i).range from
    ⟨⟨u,r.in_band (r.bottom_shift ha) hu⟩,rfl⟩)

end
end PhaseTwo.Manuscript.Long
