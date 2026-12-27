import CharTwo.LocalShortBracket

/-!
# The replacement intertwines the restricted squares modulo the image

On a nonzero weight line the square is zero. On the toral kernel the
replacement is the identity. Polarization then uses the bracket lemma.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b : F.P} {x : G.lie}

theorem RootGroups.RootSpaces.signed_square (h : p.RootSpaces) (hb : b ∈ d.signedRoots)
    (hx : F.T.Weight b x) : G.rsq x = 0 := by
  rcases (d.mem_signedRoots _).mp hb with he|he
  · obtain ⟨c,rfl⟩ := h.plus _ he _ hx
    rw [← G.model_rsq,G.model.squareMap_smul,G.model_rsq,Parameter.vector_square,smul_zero]
  obtain ⟨c,rfl⟩ := h.minus _ he _ (show F.T.Weight (- -b) x by rw [neg_neg];exact hx)
  rw [← G.model_rsq,G.model.squareMap_smul,G.model_rsq,Parameter.vector_square,smul_zero]

namespace DominantRoot
variable (g : d.DominantRoot a) (h : p.RootSpaces)
include g h

theorem slice_square (s : d.Slice a b x) :
    G.rsq (g.shifted h x) = g.shifted h (G.rsq x) := by
  rcases s.source with he|⟨e,ht,_⟩
  · rw [h.signed_square he s.weight,map_zero]
    by_cases hc : d.StringCenter a b
    · rw [g.shifted_at h hc s.weight,localAd_sq,
        h.signed_square ((d.mem_signedRoots _).mpr (Or.inl hc.top)) (g.up_weight h hc s.weight),
        map_zero]
    rw [g.unchanged h hc s.weight,h.signed_square he s.weight]
  subst b
  rw [g.shifted_zero h s.weight,
    g.shifted_zero h (F.T.tangent_weight_zero (F.T.tangent_sq ht))]

theorem flat_square (hx : x ∈ d.flatSpace a) :
    G.rsq (g.shifted h x) - g.shifted h (G.rsq x) ∈ (p.lowerMap a).range := by
  let P (v : G.lie) := v ∈ d.flatSpace a ∧
    G.rsq (g.shifted h v) - g.shifted h (G.rsq v) ∈ (p.lowerMap a).range
  suffices P x from this.2
  apply flat_induction (P := P) hx
  · intro b v s
    refine ⟨s.mem,?_⟩
    rw [g.slice_square h s,sub_self]
    exact Submodule.zero_mem _
  · refine ⟨Submodule.zero_mem _,?_⟩
    rw [map_zero,show G.rsq 0 = 0 from Subtype.ext (show (0 : G.Dual)*0 = 0 from mul_zero _),
      map_zero,sub_self]
    exact Submodule.zero_mem _
  · intro v w hv hw
    refine ⟨Submodule.add_mem _ hv.1 hw.1,?_⟩
    rw [map_add,← G.model_rsq,G.model.squareMap_add,← G.model_rsq (v+w),G.model.squareMap_add,
      map_add,map_add,add_sub_add_comm,add_sub_add_comm,G.model_rsq,G.model_rsq,
      G.model_rsq,G.model_rsq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hv.2 hw.2) (g.flat_bracket h hv.1 hw.1)
  intro c v hv
  refine ⟨Submodule.smul_mem _ _ hv.1,?_⟩
  rw [map_smul,← G.model_rsq,G.model.squareMap_smul,← G.model_rsq (c • v),G.model.squareMap_smul,
    map_smul,← smul_sub,G.model_rsq,G.model_rsq]
  exact Submodule.smul_mem _ _ hv.2

end DominantRoot
end
end CharTwo.AffineGroup.Flag.Data
