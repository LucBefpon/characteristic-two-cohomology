import PhaseTwo.ManuscriptEarlyLongBands

/-! # Root brackets perpendicular to or at the ends of a string -/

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
variable {a b : r.F.P} {x y : G.lie}

theorem Frame.root_square (ha : a ≠ 0) (hx : r.F.T.Weight a x) : G.rsq x = 0 := by
  by_cases hn : x = 0
  · rw [hn,G.local_rsq_zero]
  rcases r.spaces.support _ ha _ hn hx with h | h
  · obtain ⟨c,hc⟩ := r.spaces.plus _ h _ hx
    rw [hc,lie_square_smul,Parameter.vector_square,smul_zero]
  · obtain ⟨c,hc⟩ := r.spaces.minus _ h _ (by rwa [neg_neg])
    rw [hc,lie_square_smul,Parameter.vector_square,smul_zero]

theorem Frame.arrow_iff (ha : a ∈ r.d.signedRoots) (hb : b ∈ r.d.signedRoots)
    (hx : r.F.T.Weight a x) (hy : r.F.T.Weight b y) (hn : x ≠ 0) (hm : y ≠ 0) :
    G.model.ad x y ≠ 0 ↔ G.model.ad (rootVec r.p a) (rootVec r.p b) ≠ 0 := by
  obtain ⟨c,hc⟩ := r.same_line (r.d.signedRoot_ne ⟨_,ha⟩)
    (rootVec_weight r.signed r.p ha) (rootVec_ne r.spaces ha) hx
  obtain ⟨e,he⟩ := r.same_line (r.d.signedRoot_ne ⟨_,hb⟩)
    (rootVec_weight r.signed r.p hb) (rootVec_ne r.spaces hb) hy
  have hc' : c ≠ 0 := fun h => hn (by rw [hc,h,zero_smul])
  have he' : e ≠ 0 := fun h => hm (by rw [he,h,zero_smul])
  rw [hc,he,map_smul,G.model.ad_symm,map_smul,G.model.ad_symm]
  simp only [ne_eq,smul_eq_zero,hc',he',false_or]

/-- Transport the needed two cases of the string rule to a dominant root. -/
theorem Frame.arrow (ha : a ∈ r.d.signedRoots) (hb : b ∈ r.d.signedRoots)
    (hx : r.F.T.Weight a x) (hy : r.F.T.Weight b y) (hn : x ≠ 0) (hm : y ≠ 0) :
    (pair b (signedCoroot r.d a) = 0 → G.model.ad x y = 0) ∧
    (pair b (signedCoroot r.d a) = -2 → b ≠ -a → G.model.ad x y ≠ 0) := by
  obtain ⟨c,hc,u,g,hdom,hg,hu,hmet,hus⟩ := exists_weyl_dominant r.spaces.support ha
  let gd : r.d.DominantRoot c := ⟨r.spaces.support,r.nd,hc,hdom⟩
  have he := (r.arrow_iff ha hb hx hy hn hm).trans
    (ad_rootVec_ne_zero_iff_weyl r.spaces hg hus ha hb)
  rw [hu,rootVec_neg_pos r.signed r.p hc] at he
  have hp : pair (u b) (r.d.coroot c) = -pair b (signedCoroot r.d a) := by
    have h := metric_pair_signed r.signed (hus _ ha) (u b)
    rw [hmet,hmet] at h
    have heq := mul_right_cancel₀ (signedRoot_metric_pos ha).ne'
      (h.trans (metric_pair_signed r.signed ha b).symm)
    rw [hu,signedCoroot_neg r.signed ((r.d.mem_signedRoots _).mpr (.inl hc)),
      signedCoroot_of_mem_roots r.d hc,pair_neg] at heq
    omega
  constructor
  · intro hz
    by_contra hne
    exact he.mp hne (gd.perp_zero r.spaces (by rw [hp,hz,neg_zero])
      (r.d.signedRoot_ne ⟨_,hus _ hb⟩) (rootVec_weight r.signed r.p (hus _ hb)))
  · intro hz hne
    have hpos := gd.from_signed (hus _ hb) (by omega)
    have hne' : u b ≠ c := fun h => hne (u.injective (by rw [map_neg,hu,neg_neg,h]))
    apply he.mpr
    rw [rootVec_of_pos r.p hpos]
    exact gd.high_arrow r.spaces hpos hne' (by omega)

theorem Frame.perp (ha : a ∈ r.d.signedRoots) (hb : b ∈ r.d.signedRoots)
    (hp : pair b (signedCoroot r.d a) = 0) (hx : r.F.T.Weight a x) (hy : r.F.T.Weight b y) :
    G.model.ad x y = 0 := by
  by_cases hn : x = 0
  · rw [G.model.ad_symm,hn,map_zero]
  by_cases hm : y = 0
  · rw [hm,map_zero]
  exact (r.arrow ha hb hx hy hn hm).1 hp

end
end PhaseTwo.Manuscript.Long
