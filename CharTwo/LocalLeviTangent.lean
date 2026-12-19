import CharTwo.LocalLeviCentral

/-!
# Tangent image and torus weights of the perpendicular subgroup

Every nonzero ambient component of an infinitesimal element has
perpendicular weight. The translation invariant equation detects
the remaining toral component. Restriction identifies the nonzero
weights without multiplicities merging.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {v : G.lie}

namespace LeviInput
variable (L : LeviInput p a)

theorem injective (hb : Lattice.pair b (d.coroot a) = 0) (hc : Lattice.pair c (d.coroot a) = 0)
    (he : L.restrict b = L.restrict c) : b = c := by
  apply sub_eq_zero.mp
  apply L.inj
  · rw [sub_pair,hb,hc,sub_zero]
  rw [map_sub,he,sub_self]

theorem restrict_weight (hw : F.T.Weight b v) : L.S.Weight (L.restrict b) v := by
  intro t
  obtain ⟨u,hu,hu'⟩ := L.incl t
  rw [← hu,hw,hu']

theorem toral (hv : v ∈ subgroupLie L.subgroup) (ht : v ∈ subgroupLie F.T.τ.range) :
    v ∈ F.toralKernel a := by
  apply L.cuts
  refine ⟨ht,LinearMap.mem_ker.mpr ?_⟩
  have he := hv (L.c-1) (fun x hx => by rw [map_sub,L.value hx,map_one,sub_self])
  rw [map_sub,((G.mem_lie _).mp v.property).one,sub_zero] at he
  exact he

variable [Infinite K] [CharP K 2]

theorem perp_le (h : p.RootSpaces) : d.perpSpace a ≤ subgroupLie L.subgroup := by
  apply Submodule.span_le.mpr
  rintro v ⟨b,hb,hw⟩
  rcases hw with hw|hw
  · obtain ⟨u,rfl⟩ := h.plus b (Finset.mem_filter.mp hb).1 v hw
    exact (subgroupLie L.subgroup).smul_mem u
      ((line p true b hb).vector_in (L.line_sub true hb))
  obtain ⟨u,rfl⟩ := h.minus b (Finset.mem_filter.mp hb).1 v hw
  exact (subgroupLie L.subgroup).smul_mem u
    ((line p false b hb).vector_in (L.line_sub false hb))

theorem flat_le (h : p.RootSpaces) : d.flatSpace a ≤ subgroupLie L.subgroup := by
  rw [flatSpace,← L.tangent]
  exact sup_le (Hull.lie_le L.torus_sub) (L.perp_le h)

end LeviInput

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

theorem weightProj_torus (d : F.Data) (b : F.P) (v : G.lie) (t : TorusPoints K F.rank) :
    d.weightProj b (localAd (F.T.τ t) v) = localAd (F.T.τ t) (d.weightProj b v) := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hw := d.weightProj_weight i v
  rw [show d.adSplit.proj i v = d.weightProj i v from rfl,hw,map_smul]
  by_cases he : b = i
  · rw [he,d.weightProj_same hw,hw]
  rw [d.weightProj_other he hw,map_zero,smul_zero]

namespace LeviInput
variable (L : LeviInput p a)

theorem projected {i : Lattice L.rank} (hw : L.S.Weight i v) (b : F.P) :
    L.S.Weight i (d.weightProj b v) := by
  intro t
  obtain ⟨u,hu,_⟩ := L.incl t
  rw [← hu,← d.weightProj_torus,hu,hw,map_smul]

theorem proj_perp (hv : v ∈ subgroupLie L.subgroup) (hn : d.weightProj b v ≠ 0) :
    Lattice.pair b (d.coroot a) = 0 := by
  apply powers_separate (K := K)
  intro z
  have he := congrArg (d.weightProj b) (lineCentralizer_ad (Hull.lie_le L.centralizes hv) z)
  rw [d.weightProj_torus,d.weightProj_weight b v,character_pair] at he
  exact Units.ext (smul_left_injective K hn (he.trans (one_smul K _).symm))

theorem remaining (h : p.RootSpaces) (hv : v ∈ subgroupLie L.subgroup) :
    v - d.weightProj 0 v ∈ d.perpSpace a := by
  apply d.weightProj_induction
  intro b
  rw [map_sub]
  by_cases hb : b = 0
  · rw [hb,d.weightProj_same (d.weightProj_weight 0 v),sub_self]
    exact Submodule.zero_mem _
  rw [d.weightProj_other hb (d.weightProj_weight 0 v),sub_zero]
  by_cases hn : d.weightProj b v = 0
  · rw [hn]
    exact Submodule.zero_mem _
  have hw := d.weightProj_weight b v
  exact perpSpace_mem ((d.mem_signedRoots _).mpr (h.support b hb _ hn hw)) (L.proj_perp hv hn) hw

theorem lie (h : p.RootSpaces) (ht : F.T.SelfCentralizing) :
    subgroupLie L.subgroup = d.flatSpace a := by
  apply le_antisymm _ (L.flat_le h)
  intro v hv
  have hr := L.remaining h hv
  have hv' := (subgroupLie L.subgroup).sub_mem hv (L.perp_le h hr)
  rw [sub_sub_cancel] at hv'
  exact Submodule.mem_sup.mpr ⟨_,L.toral hv' (ht _ (d.weightProj_weight 0 v)),_,hr,
    add_sub_cancel _ _⟩

theorem zero_weight (ht : F.T.SelfCentralizing) (hv : v ∈ subgroupLie L.subgroup)
    (hw : L.S.Weight 0 v) : v ∈ subgroupLie L.S.τ.range := by
  rw [L.tangent]
  apply L.toral hv
  apply d.weightProj_induction
  intro b
  by_cases hn : d.weightProj b v = 0
  · rw [hn]
    exact Submodule.zero_mem _
  have he := (L.restrict_weight (d.weightProj_weight b v)).unique (L.projected hw b) hn
  rw [L.inj b (L.proj_perp hv hn) he]
  exact ht _ (d.weightProj_weight _ _)

end LeviInput
end
end CharTwo.AffineGroup.Flag.Data
