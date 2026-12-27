import PhaseTwo.ManuscriptEarlyLongStructure
import PhaseTwo.ManuscriptEarlyLongCorrection

/-! # A section on which the correction vanishes -/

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

/-- The section is adjusted along the central defect before taking
its singleton and shifted components. -/
def Frame.v : r.W →ₗ[K] G.lie := r.raw - r.H.comp (r.γ.comp r.raw)

theorem Frame.v_eq (w : r.W) : r.v w = r.raw w - r.H (r.γ (r.raw w)) := rfl

theorem Frame.v_mem (w : r.W) : r.v w ∈ r.V :=
  r.V.sub_mem (r.raw_mem w) (r.D_le (r.Hγ _))

theorem Frame.v_zero (w : r.W) (h : r.v w ∈ r.D) : w.1 = 0 := by
  apply r.raw_zero
  rw [r.v_eq] at h
  simpa only [sub_add_cancel] using r.D.add_mem h (r.Hγ (r.raw w))

theorem Frame.v_normal (w : r.W) : r.H (r.γ (r.single (r.v w))) = 0 := by
  rw [r.γ_single,r.v_eq,map_sub,map_sub,r.Hγ_id (r.Hγ (r.raw w)),sub_self]

variable [Algebra.FiniteType K B]

theorem Frame.v_error (w : r.W) : G.rsq (r.v w) - r.v (r.product.rsq w) ∈ r.D := by
  have hs := r.D_square (r.Hγ (r.raw w))
  have hc := r.D_central (r.Hγ (r.raw w)) (r.raw_mem w)
  rw [r.v_eq,r.v_eq,sub_eq_add_neg (r.raw w),
    neg_eq_of_add_eq_zero_left (twice K _),lie_square_sum,G.model.ad_symm,hc,add_zero]
  have he := r.D.add_mem (r.D.add_mem (r.raw_error w) hs) (r.Hγ (r.raw (r.product.rsq w)))
  convert he using 1
  abel

def Frame.m : r.W →ₗ[K] G.lie := r.single.comp r.v

theorem Frame.m_mem (w : r.W) : r.m w ∈ r.V := r.V_single (r.v_mem w)

theorem Frame.m_plain (w : r.W) : r.m w ∈ r.Plain := r.single_mem (r.v_mem w)

theorem Frame.m_error (w : r.W) : G.rsq (r.m w) - r.m (r.product.rsq w) ∈ r.D := by
  have h := r.v_error w
  have h' := r.single_plain (r.toral_plain (r.D_toral h))
  have he : r.single (G.rsq (r.v w)) - r.single (r.v (r.product.rsq w)) ∈ r.D := by
    rw [← map_sub,h']
    exact h
  change G.rsq (r.single (r.v w)) - r.single (r.v (r.product.rsq w)) ∈ r.D
  simpa only [sub_add_sub_cancel] using r.D.add_mem (r.single_error (r.v_mem w)) he

theorem Frame.m_square (w : r.W) :
    G.rsq (r.m w) = r.m (r.product.rsq w) + r.H (r.γ (G.rsq (r.m w))) := by
  have h := r.Hγ_id (r.m_error w)
  have hz : r.H (r.γ (r.m (r.product.rsq w))) = 0 := r.v_normal _
  rw [map_sub,map_sub,hz,sub_zero] at h
  rw [h]
  abel

theorem Frame.shift_cycle (w : r.W) (i : r.I) :
    r.lowering i (r.v (r.product.rsq w)) = G.model.ad (r.m w) (r.lowering i (r.v w)) := by
  have h := r.lowering_plain (r.toral_plain (r.D_toral (r.v_error w))) i
  rw [map_sub,sub_eq_zero,r.lowering_square (r.v_mem w)] at h
  exact h.symm

end
end PhaseTwo.Manuscript.Long
