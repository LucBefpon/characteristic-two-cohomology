import PhaseTwo.ManuscriptEarlyLongOrbit
import PhaseTwo.ManuscriptEarlyLongKernel

/-! # Singleton and toral components of a putative boundary -/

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
variable {a : r.F.P} {x : G.lie} {w : r.W}

theorem Frame.orbit_toral (x : G.lie) :
    r.d.weightProj 0 (G.model.ad r.y x) ∈ r.H.range := by
  rw [r.orbit_coord]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [zero_add]
  obtain ⟨c,hc⟩ := r.same_line (r.d.signedRoot_ne ⟨_,r.high_signed i⟩)
    (r.high_weight i) (r.high_ne i) (r.d.weightProj_weight i.val x)
  rw [hc,map_smul,r.axis_eq]
  exact Submodule.smul_mem _ _ (r.axis_range i (Submodule.mem_span_singleton_self _))

theorem Frame.orbit_plain (ha : r.plain a) (hs : a ∈ r.d.signedRoots) (x : G.lie) :
    r.d.weightProj a (G.model.ad r.y x) = 0 := by
  rw [r.orbit_coord]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : a+i.val ≠ 0 := by
    intro h
    have hp := congrArg (fun b => pair b (r.d.coroot i.val)) h
    rw [add_pair,r.fixed_pair ha.1,r.two,zero_pair] at hp
    contradiction
  have hz : r.d.weightProj (a+i.val) x = 0 := by
    by_contra hn
    exact ha.2 i ⟨Finset.mem_filter.mpr ⟨hs,ha.1⟩,
      r.signed_of hne (r.d.weightProj_weight _ _) hn⟩
  rw [hz,map_zero]

variable [Algebra.FiniteType K B]

theorem Frame.m_boundary (he : r.rep w = G.model.ad r.y x) : r.m w ∈ r.D := by
  rw [← r.intersection]
  refine ⟨?_,r.m_mem w⟩
  apply r.d.weightProj_induction
  intro a
  by_cases h : a = 0
  · subst a
    rw [← r.rep_fixed w (map_zero r.w),he]
    exact r.orbit_toral x
  by_cases h' : r.plain a
  · by_cases hn : r.d.weightProj a (r.m w) = 0
    · rw [hn]
      exact Submodule.zero_mem _
    have hs := r.signed_of h (r.d.weightProj_weight _ _) hn
    rw [← r.rep_fixed w h'.1,he,r.orbit_plain h' hs]
    exact Submodule.zero_mem _
  rw [r.m_plain w a h']
  exact Submodule.zero_mem _

end
end PhaseTwo.Manuscript.Long
