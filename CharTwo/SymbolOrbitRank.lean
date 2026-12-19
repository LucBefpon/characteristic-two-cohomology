import CharTwo.SymbolOrbitMultiplicity

/-!
# Root rank from the projective flag orbit

Toral zero directions and the extremal flag orbit suffice for the
rank bound and all rank-one parameter choices. This proof uses no
initial choice of root groups or simple roots.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Point CharTwo.Lattice Symbol
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup V] [Module K V] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {π : Action K (G.Point K) V} {i a : F.P}
    {x : V} {v w : G.lie}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem rootEmbedding_contains (d : F.Data) (j : d.signedRoots) :
    d.signedVector j ∈ LinearMap.range d.rootEmbedding := by
  refine ⟨(0,Pi.single j 1),?_⟩
  rw [rootEmbedding_apply,Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp only [Pi.single_eq_of_ne hk,zero_smul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

namespace ExtremeOrbit
variable (H : d.ExtremeOrbit π i x) (red : G.Reductive) (hc : F.T.SelfCentralizing)
include H red hc

theorem spans (ha : a ∈ d.signedRoots) (hv : v ≠ 0)
    (hp : F.T.Weight a v) (hq : F.T.Weight a w) : ∃ c : K, w = c • v := by
  rcases (d.mem_signedRoots _).mp ha with h|h
  · obtain ⟨g,hg⟩ := d.reflection_normalizes _ h
    have hu := Implements.adjoint hg hp
    have ht := Implements.adjoint hg hq
    rw [d.reflection_neg _ h] at hu ht
    obtain ⟨c,he⟩ := H.negative_spans red hc h ((localAdEquiv g).map_ne_zero_iff.mpr hv) hu ht
    refine ⟨c,(localAdEquiv g).injective ?_⟩
    change localAd g w = localAd g (c • v)
    rw [map_smul,he]
    rfl
  exact H.negative_spans red hc h hv (by rwa [neg_neg]) (by rwa [neg_neg])

theorem root_onto : Function.Surjective d.rootEmbedding := by
  intro y
  change y ∈ LinearMap.range d.rootEmbedding
  obtain ⟨S,u,hu,he⟩ := F.T.ad_expansion y
  rw [← he]
  refine (LinearMap.range d.rootEmbedding).sum_mem fun b hb => ?_
  obtain ⟨hw,hv⟩ := hu b hb
  by_cases h : b = 0
  · subst b
    exact ⟨(⟨_,hc _ hw⟩,0),by simp [rootEmbedding_apply]⟩
  let j : d.signedRoots := ⟨b,(d.mem_signedRoots _).mpr (H.support red b h _ hv hw)⟩
  obtain ⟨c,hh⟩ := H.spans red hc j.property (d.signedVector_ne j) (d.signedVector_weight j) hw
  rw [hh]
  exact (LinearMap.range d.rootEmbedding).smul_mem c (d.rootEmbedding_contains j)

theorem rank : d.RootRank := by
  let := G.finite_lie
  rw [RootRank,← d.rootCoordinates_rank]
  exact LinearMap.finrank_le_finrank_of_surjective (H.root_onto red hc)

theorem root_criterion : d.RootRank ∧ d.NoDouble := ⟨H.rank red hc,H.noDouble red hc⟩

end ExtremeOrbit
end
end CharTwo.AffineGroup.Flag.Data
