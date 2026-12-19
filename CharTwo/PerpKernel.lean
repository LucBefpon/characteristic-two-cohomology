import CharTwo.PerpInput

/-!
# The centralizer at a dominant root for arbitrary character lattice

The replacement on grade zero has image spanning modulo the adjoint
image and two possible exceptional lines. The two exceptions cannot
occur simultaneously, since the root and coroot pair to two.
-/
namespace CharTwo.AffineGroup.Flag.Data.DominantRoot
open CharTwo.Lattice CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {a b : F.P} {p : d.RootGroups} {x : G.lie} (g : d.DominantRoot a)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
local notation "T" => p.operatorAt g.root
local notation "r" => p.root a g.root

include g

omit [Algebra.FiniteType K A] in
theorem even_coroot (p : d.RootGroups) {b : F.P} (he : a = b+b) :
    (p.root _ g.root).corootTangent ≠ 0 := by
  have ht := g.two
  nth_rw 1 [he,add_pair] at ht
  apply (p.root _ g.root).coroot_ne (b := b)
  rw [show Lattice.pair b (d.coroot a) = 1 by omega,Int.cast_one]
  exact one_ne_zero

theorem primitive_vector (p : d.RootGroups) {v : F.Y} (hv : Lattice.pair a v = 1) :
    p.vectors a ∈ (p.operatorAt g.root).image := by
  obtain ⟨x,hx⟩ := F.T.cocharacter_velocity v
  refine ⟨-x,?_⟩
  change G.model.ad (p.vectors a) _ = _
  rw [map_neg,G.model.ad_symm,F.T.tangent_ad hx.toral (p.vectors_weight g.root),
    F.T.dChar_neg hx.toral,hx.pairing,hv,Int.cast_one,neg_smul,one_smul,neg_neg]

include h

theorem shifted_upper (hx : x ∈ d.flatSpace a) :
    G.model.ad (r).plus.vector (g.shifted h x) ∈ (T).image := by
  apply flat_induction hx
  · intro b v s
    by_cases hc : d.StringCenter a b
    · have hw := (r).plus.vector_weight.ad (g.shifted_weight h hc s.weight)
      rw [add_sub_cancel] at hw
      exact g.center_hit h hc hw
    rw [g.unchanged h hc s.weight,G.model.ad_symm,g.slice_upper s hc]
    exact Submodule.zero_mem _
  · rw [map_zero,map_zero]
    exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add,map_add]
    exact Submodule.add_mem _ hu hv
  intro c u hu
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ _ hu

theorem flat_killed : d.flatSpace a ≤ (T).kernel :=
  flat_le _ fun s => g.slice_zero h s

omit h in
theorem coroot_central (p' : d.RootGroups) :
    d.flatSpace a ≤ LinearMap.ker (G.model.ad (p'.root a g.root).corootTangent) :=
  flat_le _ fun s => LinearMap.mem_ker.mpr ((p'.root _ g.root).coroot_orthogonal s.perp s.weight)

include ht

theorem centralizer_span {M : Submodule K G.lie} (hi : (T).image ≤ M)
    (hf : ∀ x ∈ d.flatSpace a, g.shifted h x ∈ M)
    (hm : p.vectors a ∈ M) (hp : (r).corootTangent = 0 → (r).plus.vector ∈ M) :
    (T).kernel ≤ M := by
  intro v hv
  apply d.weightProj_induction
  intro b
  let x := d.weightProj b v
  have hk : p.lowerMap a x = 0 := d.weightProj_kernel (p.vectors_weight g.root) hv b
  have hw : F.T.Weight b x := d.weightProj_weight b v
  change x ∈ M
  by_cases hz : x = 0
  · rw [hz]; exact M.zero_mem
  by_cases hb : b = 0
  · subst b
    have hx := ht x hw
    have hh : x ∈ F.toralKernel a := ⟨hx,(h.toral_kernel g.root hx).mp hk⟩
    exact g.shifted_zero h hw ▸ hf _ (Submodule.mem_sup_left hh)
  by_cases h₀ : Lattice.pair b (d.coroot a) = 0
  · by_cases hc : d.StringCenter a b
    · exact hi (g.center_hit h hc hw)
    have hs := (d.mem_signedRoots _).mpr (h.support _ hb _ hz hw)
    exact g.unchanged h hc hw ▸ hf _ (Submodule.mem_sup_right (perpSpace_mem hs h₀ hw))
  by_cases h₁ : Lattice.pair b (d.coroot a) = 2
  · by_cases he : b = a
    · subst b
      obtain ⟨c,hc⟩ := h.plus _ g.root _ hw
      have hn : c ≠ 0 := fun e => hz (by rw [hc,e,zero_smul])
      rw [hc,RootGroups.lowerMap,map_smul,p.vectors_eq g.root,Root.coroot_bracket _ g.root] at hk
      rw [hc]
      exact M.smul_mem _ (hp ((smul_eq_zero.mp hk).resolve_left hn))
    exact (hz (g.high_injective h (g.pos_weight hw hz (by omega)) he h₁.ge hw hk)).elim
  by_cases h₂ : Lattice.pair b (d.coroot a) = -2
  · by_cases he : b = -a
    · subst b
      obtain ⟨c,hc⟩ := h.minus _ g.root _ hw
      rw [hc,← p.vectors_eq g.root]
      exact M.smul_mem _ hm
    obtain ⟨z,hz',e⟩ := g.bottom_preimage h he h₂ hw hz
    rw [← e]
    exact hf _ (Submodule.mem_sup_right hz')
  exact hi (g.odd_exact h hw hk h₀ h₁ h₂)

end
end CharTwo.AffineGroup.Flag.Data.DominantRoot
