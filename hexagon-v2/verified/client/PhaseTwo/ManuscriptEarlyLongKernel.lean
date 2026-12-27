import PhaseTwo.ManuscriptEarlyLongAssembly

/-! # The displayed representatives are cycles -/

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

open CharTwo.Lattice
variable {i j : r.I} {x : G.lie}

abbrev Frame.rep := representative r.m r.block

theorem Frame.rep_eq (w : r.W) :
    r.rep w = r.m w + ∑ i, (r.lower i w + r.b w i • r.high i) :=
  representative_apply r.m r.block w

omit [Algebra.FiniteType K B] in
theorem Frame.low_killed (hx : x ∈ r.layer i (-2)) : G.model.ad r.y x = 0 := by
  rw [r.y_eq,G.model.ad_symm,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i = j
  · subst j
    exact r.layer_comm hx (r.low_layer i) (.inr rfl)
  exact r.mutual hx (r.low_layer j) h (.inr rfl) (.inr rfl)

omit [Algebra.FiniteType K B] in
theorem Frame.high_image (i : r.I) : G.model.ad r.y (r.high i) = r.axis i := by
  rw [r.y_eq,G.model.ad_symm,map_sum,Finset.sum_eq_single i]
  · rw [G.model.ad_symm,r.axis_eq]
  · exact fun j _ hj => r.mutual (r.high_layer i) (r.low_layer j) (Ne.symm hj)
      (.inl rfl) (.inr rfl)
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem Frame.V_killed (hx : x ∈ r.V) : G.model.ad r.y x = 0 := by
  rw [r.y_eq,G.model.ad_symm,map_sum]
  exact Finset.sum_eq_zero fun i _ => r.V_low hx i

theorem Frame.rep_ker (w : r.W) : G.model.ad r.y (r.rep w) = 0 := by
  rw [r.rep_eq,map_add,r.V_killed (r.m_mem w),zero_add,map_sum,← r.b_ker w,r.H_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_add,map_smul,r.low_killed (r.lower_mem i w),r.high_image,zero_add]

theorem Frame.rep_fixed (w : r.W) {a : r.F.P} (ha : r.w a = a) :
    r.d.weightProj a (r.rep w) = r.d.weightProj a (r.m w) := by
  rw [r.rep_eq,map_add,map_sum,Finset.sum_eq_zero,add_zero]
  intro i _
  have h₁ : ¬r.profile i (-2) a := fun h => by
    have hh := h.1;rw [r.fixed_pair ha] at hh;contradiction
  have h₂ : ¬r.profile i 2 a := fun h => by
    have hh := h.1;rw [r.fixed_pair ha] at hh;contradiction
  rw [map_add,map_smul,r.lower_mem i w a h₁,r.high_layer i a h₂,smul_zero,zero_add]

end
end PhaseTwo.Manuscript.Long
