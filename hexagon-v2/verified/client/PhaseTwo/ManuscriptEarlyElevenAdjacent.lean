import PhaseTwo.ManuscriptEarlyElevenCartan

/-! # Two adjacent descending simple roots force their sum -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [Infinite K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

theorem acute_bound (ha : a ∈ d.roots) (h : 0 < pair b (d.coroot a)) :
    d.metric a a ≤ 2 * d.metric b a := by
  have hu := mul_le_mul_of_nonneg_right (show 1 ≤ pair b (d.coroot a) by omega)
    (d.metric_nonneg a)
  rwa [one_mul,d.metric_pair ha b] at hu

theorem obtuse_bound (ha : a ∈ d.roots) (h : pair b (d.coroot a) < 0) :
    2 * d.metric b a ≤ -d.metric a a := by
  have hu := mul_le_mul_of_nonneg_right (show pair b (d.coroot a) ≤ -1 by omega)
    (d.metric_nonneg a)
  rwa [neg_one_mul,d.metric_pair ha b] at hu

/-- For two nonperpendicular simple descents, the positive root is their
sum. The six integral pairing bounds force the squared norm of the
difference to be nonpositive. -/
theorem adjacent (ha : a ∈ d.roots) (hb : b ∈ d.roots) (hc : c ∈ d.roots)
    (hx : 0 < pair c (d.coroot a)) (hy : 0 < pair c (d.coroot b))
    (hu : pair b (d.coroot a) < 0) (hv : pair a (d.coroot b) < 0) :
    c = a+b ∧ pair b (d.coroot a) = -1 ∧ pair a (d.coroot b) = -1 := by
  have h₁ := acute_bound ha hx
  have h₂ := acute_bound hb hy
  have h₃ := acute_bound hc ((d.pair_positive_iff hc ha).mp hx)
  have h₄ := acute_bound hc ((d.pair_positive_iff hc hb).mp hy)
  have h₅ := obtuse_bound ha hu
  have h₆ := obtuse_bound hb hv
  rw [d.metric_symm a c] at h₃
  rw [d.metric_symm b c] at h₄
  rw [d.metric_symm b a] at h₅
  have he : c = a+b := by
    by_contra hn
    have h := d.metric_pos (sub_ne_zero.mpr hn)
    rw [d.metric_sub,d.metric_symm c (c-(a+b)),d.metric_sub,
      d.metric_symm (a+b) (c-(a+b)),d.metric_sub,
      d.index_metric_add,d.index_metric_add,d.metric_symm c (a+b),d.index_metric_add,
      d.metric_symm a (a+b),d.metric_symm b (a+b),
      d.index_metric_add,d.index_metric_add,d.metric_symm b a,
      d.metric_symm a c,d.metric_symm b c] at h
    omega
  rw [he,add_pair,(d.reflection a ha).1] at hx
  rw [he,add_pair,(d.reflection b hb).1] at hy
  exact ⟨he,by omega,by omega⟩

end
end PhaseTwo.Manuscript.Parabolic
