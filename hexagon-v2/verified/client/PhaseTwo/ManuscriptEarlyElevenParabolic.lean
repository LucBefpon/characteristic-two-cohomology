import PhaseTwo.ManuscriptEarlyElevenSmooth

/-! # Proposition 11.8, geometric parabolics and restriction -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} {ι : P.Hom G}

omit [Algebra.FiniteType K A] in
theorem smooth_criterion (hp : p.RootSpaces) (hd : d.NoDouble)
    (hi : ι.ClosedImmersion) (sm : P.Smooth)
    (hb : F.minus ≤ (ι.point (R := K)).range) (ha : a ∈ d.signedRoots) :
    a ∈ parabolicRoots d (simpleSet d (ι.point (R := K)).range) ↔
      line F (ι.point (R := K)).range (-a) := by
  let H := (ι.point (R := K)).range
  have hs : stable d (line F H) := by
    intro b hu hmb c _ hmc
    obtain ⟨v,hv,hw,hn⟩ := hmc
    let r := p.root b hu
    have ht := whole_line hp hmb ((d.positive _).mp hu).1 r.plus.vector_weight
    have hx := line_subgroup hp.support hd hi sm (torus_le hb) (positive_signed hu) r.plus ht 1
    have hz : r.n ∈ H := by
      rw [r.representative]
      exact H.mul_mem (H.mul_mem hx (hb (r.negative 1).1)) hx
    exact ⟨localAd r.n v,
      Highest.subgroupLie_localAd_mem
        (fun _ hu => H.mul_mem (H.mul_mem hz hu) (H.inv_mem hz)) hv,
      r.implements.adjoint hw,(localAdEquiv r.n).map_ne_zero_iff.mpr hn⟩
  rw [mem_parabolicRoots]
  exact ⟨fun h => h.elim (negative hp hb a) (subset_support hp.support hd hs),
    fun h => ((d.mem_signedRoots a).mp ha).imp_right
      (fun hn => support_subset hp.support hd (negative hp hb) hs hn h)⟩

theorem smooth_range (hp : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    (hi : ι.ClosedImmersion) (sm : P.Smooth) (hb : F.minus ≤ (ι.point (R := K)).range) :
    ι.tangent.range =
      subLie p (parabolicRoots_subset_signedRoots d (simpleSet d (ι.point (R := K)).range)) :=
  (tangent_image hi (P.separating_of_smooth sm)).trans
    (lie_by_criterion hp ht hb (fun ha => smooth_criterion hp hd hi sm hb ha))

omit [Algebra.FiniteType K A] in
theorem smooth_roots (hp : p.RootSpaces) (hd : d.NoDouble)
    (hi : ι.ClosedImmersion) (sm : P.Smooth)
    (hb : F.minus ≤ (ι.point (R := K)).range) (ha : a ∈ d.signedRoots) :
    a ∈ parabolicRoots d (simpleSet d (ι.point (R := K)).range) ↔
      rootVec p a ha ∈ ι.tangent.range := by
  rw [tangent_image hi (P.separating_of_smooth sm),smooth_criterion hp hd hi sm hb ha]
  exact ⟨fun h => whole_line hp h (neg_ne_zero.mpr (d.signedRoot_ne ⟨_,ha⟩))
      (rootVec_weight p ha),fun h => ⟨_,h,rootVec_weight p ha,rootVec_ne p hp ha⟩⟩

/-- For a smooth closed subgroup containing the negative Borel,
restriction of the actual first-kernel Ext algebra is surjective through degree two. -/
theorem proposition11_8_restriction (d : F.Data) (red : G.Reductive) (hi : ι.ClosedImmersion)
    (sm : P.Smooth) (hb : F.minus ≤ (ι.point (R := K)).range) :
    ∀ q ≤ 2, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι.pullExt x = y := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hp := rank.spaces hd
  exact CharTwo.AstraSprint.ZeroT.general_firstExt ι red _ hp rank.central hd
    (simple_subset d (ι.point (R := K)).range) (ι.inj_tangent hi)
      (smooth_range hp rank.central hd hi sm hb)

end
end PhaseTwo.Manuscript.Parabolic
