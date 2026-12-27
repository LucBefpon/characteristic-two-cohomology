import PhaseTwo.ManuscriptEarlyLongCoordinates
import PhaseTwo.ManuscriptEarlyLongSingleton

/-! # Injectivity modulo the tangent space to the orbit -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

variable {x : G.lie} {w : r.W}

theorem Frame.b_boundary (he : r.rep w = G.model.ad r.y x) : r.b w = 0 := by
  funext i
  apply smul_left_injective K (r.high_ne i)
  change r.b w i • r.high i = (0:K) • r.high i
  rw [zero_smul,← r.rep_high,he,r.orbit_high]

theorem Frame.a_boundary (he : r.rep w = G.model.ad r.y x) : r.a w ∈ r.Cmap.range := by
  have ht := r.rank.central _ (r.d.weightProj_weight 0 x)
  rw [← toralAxes_range r.F] at ht
  obtain ⟨t,ht⟩ := ht
  refine ⟨t,?_⟩
  funext i
  apply smul_left_injective K (r.low_ne i)
  change r.F.T.dChar i.val (toralAxes r.F t) • r.low i = _
  rw [ht,← r.orbit_low,← he,r.rep_low]

theorem Frame.shifts_boundary (he : r.rep w = G.model.ad r.y x) (i : r.I) :
    r.lowering i (r.v w) = 0 := by
  apply r.d.weightProj_induction ⊥
  intro a
  by_cases ha : r.shift i a
  · rw [← r.rep_shift w ha,he,r.orbit_shift ha]
    exact Submodule.zero_mem _
  exact r.lowering_mem i (r.v w) a ha

theorem Frame.rep_disj (w : r.W) (h : r.rep w ∈ orbitImage r.y) : w = 0 := by
  obtain ⟨x,hx⟩ := h
  have he := hx.symm
  refine Prod.ext (r.v_zero w ?_) (r.ends_zero w (r.a_boundary he) (r.b_boundary he))
  have hm (i : r.I) : r.proj i (r.v w) = 0 := by
    rw [← r.lowering_eq,r.shifts_boundary he,map_zero]
  rw [r.decompose (r.v w),Finset.sum_eq_zero (fun i _ => hm i),add_zero]
  exact r.m_boundary he

end
end PhaseTwo.Manuscript.Long
