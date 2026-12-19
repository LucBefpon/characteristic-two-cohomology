import CharTwo.VertexOrbitRankCone
import CharTwo.VertexOrbitRankSpec

/-!
# Independence of the nonzero negative vectors

Transport through a torus element preserving the positive Borel.
The orbit formula for X is independent of the normalizations selected
when constructing the rank-one representatives for n.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Module
namespace OrbitRank
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {D E : V →ₗ[K] V} {B : Submodule K V} {m : ℕ}

theorem Full.transport (h : Full D B m) (e : V ≃ₗ[K] V)
    (hb : ∀ v ∈ B, e v ∈ B) (hd : ∀ v, E (e v) = e (D v)) : Full E B m := by
  have he : E.comp e.toLinearMap = e.toLinearMap.comp D := LinearMap.ext hd
  have hs : e.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr e.surjective
  have hi : e.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
  constructor
  · rw [←LinearMap.range_comp_of_range_eq_top E hs,he,
      sameRank (LinearMap.ker_comp_of_ker_eq_bot _ hi),h.rank]
  apply le_antisymm (LinearMap.range_comp_le_range B.subtype E)
  rintro _ ⟨x,rfl⟩
  obtain ⟨v,rfl⟩ := e.surjective x
  have hv : D v ∈ (D.domRestrict B).range := by
    rw [h.restricted]
    exact ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := hv
  exact ⟨⟨e w.val,hb _ w.property⟩,(hd w.val).trans ((congrArg e hw).trans (hd v).symm)⟩

end OrbitRank

open CharTwo.Lattice
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
namespace Flag.Data

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem cascadeArrows (d : F.Data) : d.CascadeArrows (d.orbitPsi K) (d.orbitAlpha K) :=
  ⟨d.orbitPsi_sum K,d.orbitAlpha_apply K⟩

theorem NegativeVectors.rank_formula {E : ↥d.cascade → G.lie} (h : d.NegativeVectors E)
    (r : d.RootRank) {p : d.RootGroups} (s : p.RootSpaces) :
    OrbitRank.Full (G.model.ad (∑ i, E i)) (subgroupLie F.plus)
      (d.N - d.cascade.card + (finrank K (d.orbitPsi K).range +
        finrank K (d.orbitAlpha K).range)) := by
  let := G.finite_lie
  let a := s.support.strong p
  obtain ⟨t,ht⟩ := h.translate s a
  have hx : G.rsq p.orbitSum = 0 := by
    rw [RootGroups.orbitSum,p.tangent_sum a]
    exact (p.curve a).tangent_rsq
  have he : localAd (F.T.τ t) p.orbitSum = ∑ i, E i := by
    rw [RootGroups.orbitSum,p.tangent_sum a,ht]
  have hb : F.T.τ t ∈ F.plus := by
    have hs : F.T.τ.range ≤ F.plus := by rw [←F.opposite]; exact inf_le_left
    exact hs ⟨t,rfl⟩
  apply (d.cascadeArrows.cone r s hx).transport (localAdEquiv (F.T.τ t))
    (fun _ hv => subgroupLie_ad hv hb)
  intro v
  change G.model.ad _ (localAd (F.T.τ t) v) = localAd (F.T.τ t) (G.model.ad p.orbitSum v)
  rw [←localAd_ad,he]

theorem NegativeVectors.rank_from_cascade {E : ↥d.cascade → G.lie} (h : d.NegativeVectors E)
    (red : G.Reductive) (hx : G.rsq (∑ i, E i) = 0)
    (ht : d.t₀ ≤ d.r) (hc : finrank K (d.orbitPsi K).range +
      finrank K (d.orbitAlpha K).range = d.r + d.t₀) :
    OrbitRank.Full ((G.coneAction red.smooth).orbitDifferential (coneEval (∑ i, E i) hx))
      (subgroupLie F.plus) (d.D - d.f) := by
  let := red.domain
  let := G.finite_lie
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let s := rank.rootSpaces (rank.choices hr) hr
  have hm := (s.lattice rank.central).rank (s.longestRepresentative rank.central).involutive
  have hle : d.cascade.card ≤ d.N := Finset.card_le_card d.recursion.subset
  have hh := h.rank_formula rank s
  rw [d.D_sub_f ht,show d.N + d.t₀ = d.N - d.cascade.card +
    (finrank K (d.orbitPsi K).range + finrank K (d.orbitAlpha K).range) by omega]
  exact hh.of_ker (coneDifferential_ker red.smooth _ hx)

theorem involution_rank_from_torus (d : F.Data) (red : G.Reductive)
    {n : G.Point K} (hi : F.Implements n d.w₀.toLinearMap) (hn : n^2 = 1)
    (ht : d.t₀ ≤ d.r) (hc : finrank K ((d.orbitPsi K).comp (d.orbitAlpha K)).range = d.t₀) :
    OrbitRank.Full ((G.involutionAction red.smooth).orbitDifferential (involutionEval n hn))
      (subgroupLie F.plus) (d.D - d.f) := by
  let := red.domain
  let := G.finite_lie
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let s := rank.rootSpaces (rank.choices hr) hr
  rw [d.D_sub_f ht,←hc]
  exact (d.cascadeArrows.group rank (s.lattice rank.central) hi hn).of_ker
    (involutionDifferential_ker red.smooth n hn)

end Flag.Data
end
end CharTwo.AffineGroup
