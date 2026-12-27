import PhaseTwo.ChartProjection

/-!
# The full tangent complement of the centralizer

For either member of an exchanged pair, one parameter supplies its
entire weight line. The remaining weights occur in the centralizer.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit
variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}

variable {u : Motion G (movedOrbits d w)} {v : movedOrbits d w → G.lie}

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem range_axis (hu : u.linear = combine v) (i : movedOrbits d w) :
    v i ∈ u.linear.range := by
  classical
  refine ⟨fun j => if j = i then 1 else 0,?_⟩
  rw [hu]
  change ∑ j, (if j = i then (1 : K) else 0) • v j = v i
  simp

theorem joined_surjective (red : G.Reductive) (h : Anti F w n hs) (hw : WeylInvolution d w)
    (hn : F.Implements n w.toLinearMap) (hv : ∀ i, F.T.Weight i.val (v i))
    (hne : ∀ i, v i ≠ 0) (hu : u.linear = combine v) :
    Function.Surjective (joined u (Hull.incl (transverse (subtorus F.T hs))) n) := by
  let J := transverse (subtorus F.T hs)
  let j := Hull.incl J
  let M := (joined u j n).range
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hJ : subgroupLie J ≤ M := by
    intro x hx
    obtain ⟨z,rfl⟩ := (Hull.tangent J).ge hx
    refine ⟨(0,z,0),?_⟩
    change u.linear 0 + j.tangent z - localAd n (u.linear 0) = j.tangent z
    rw [map_zero,map_zero,zero_add,sub_zero]
  have hm (i : movedOrbits d w) : v i ∈ M ∧ localAd n (v i) ∈ M := by
    obtain ⟨c,hc⟩ := range_axis hu i
    constructor
    · refine ⟨(c,0,0),?_⟩
      change u.linear c + j.tangent 0 - localAd n (u.linear 0) = _
      rw [hc,map_zero,map_zero,map_zero,add_zero,sub_zero]
    · refine ⟨(0,0,-c),?_⟩
      change u.linear 0 + j.tangent 0 - localAd n (u.linear (-c)) = _
      rw [map_zero,map_zero,map_neg,hc,map_neg,zero_add,zero_sub,neg_neg]
  have weight (a : F.P) (ha : a ∈ d.signedRoots) :
      ∃ y ∈ M, y ≠ 0 ∧ F.T.Weight a y := by
    by_cases he : w a = a
    · obtain ⟨_,z,hz,hwz⟩ := (h.roots red d a).mpr (Finset.mem_filter.mpr ⟨ha,he⟩)
      exact ⟨j.tangent z,hJ ((Hull.tangent J).le ⟨z,rfl⟩),
        fun h₀ => hz (j.inj_tangent (Hull.onto J) (h₀.trans (map_zero _).symm)),
        (Hull.torus_weight J F.T (torus_subcentral F.T hs)).mp hwz⟩
    have he' : a ∈ movedRoots d w := Finset.mem_filter.mpr ⟨ha,he⟩
    rw [movedRoots_eq_union_movedOrbits d hw.involutive hw.signed_mem,Finset.mem_union] at he'
    rcases he' with hi|hi
    · exact ⟨_,(hm ⟨a,hi⟩).1,hne _,hv _⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨_,(hm ⟨b,hb⟩).2,(localAdEquiv n).map_ne_zero_iff.mpr (hne _),hn.adjoint (hv _)⟩
  intro x
  change x ∈ M
  rw [← weight_sum rank x]
  refine M.add_mem (hJ (lie_mono (torus_subcentral F.T hs)
    (rank.central _ (d.weightProj_weight 0 x)))) (M.sum_mem fun i hi => ?_)
  obtain ⟨y,hy,hyn,hyw⟩ := weight i hi
  obtain ⟨c,hc⟩ := rank.spans (d.signedRoot_ne ⟨i,hi⟩) hyw hyn (d.weightProj_weight i x)
  rw [hc]
  exact M.smul_mem c hy

theorem complement (red : G.Reductive) (d : F.Data) (h : Anti F w n hs)
    (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n) :
    ∃ u : Motion G (movedOrbits d w),
      Function.Bijective (joined u (Hull.incl (transverse (subtorus F.T hs))) n) := by
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let r := rank.lines hr
  have line (a : F.P) (ha : a ∈ d.signedRoots) : ∃ p : F.Parameter a, p.vector ≠ 0 := by
    rcases (d.mem_signedRoots _).mp ha with ha|ha
    · exact ⟨_,r.upper_ne _ ha⟩
    suffices h : ∃ p : F.Parameter (- - a), p.vector ≠ 0 by rwa [neg_neg] at h
    exact ⟨_,r.lower_ne _ ha⟩
  choose p hp using fun i : movedOrbits d w => line _ (moved_signed i)
  obtain ⟨u,hu⟩ := word p
  have hw := weyl_of_normalizer red d hn hi
  exact ⟨u,joined_injective h hw hn (fun i => (p i).vector_weight) hp hu,
    joined_surjective red h hw hn (fun i => (p i).vector_weight) hp hu⟩

end
end PhaseTwo.Chart
