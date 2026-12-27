import CharTwo.LocalShortResidue

/-!
# Dimension of the full and perpendicular root spaces

The signed tangent roots each carry an actual one-dimensional weight
space. The distinct weight projections extract the coefficients of a
linear relation, and the zero projection separates the torus.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups} {a b : F.P}

def signedPerp (d : F.Data) (a : F.P) :=
  d.signedRoots.filter (fun b => Lattice.pair b (d.coroot a) = 0)

theorem Signed.perp_count (s : d.Signed) (a : F.P) :
    (d.signedPerp a).card = 2 * (d.perp d.roots a).card := by
  let q := d.perp d.roots a
  have he : d.signedPerp a = q ∪ q.image (fun b => -b) := by
    ext b
    rw [signedPerp,Finset.mem_filter,d.mem_signedRoots,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro ⟨hb|hb,hp⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hb,hp⟩)
      exact Or.inr ⟨-b,Finset.mem_filter.mpr ⟨hb,by rw [neg_pair,hp,neg_zero]⟩,neg_neg _⟩
    rintro (hb|⟨c,hc,rfl⟩)
    · exact (Finset.mem_filter.mp hb).imp_left Or.inl
    obtain ⟨hc,hp⟩ := Finset.mem_filter.mp hc
    exact ⟨Or.inr (by rw [neg_neg];exact hc),by rw [neg_pair,hp,neg_zero]⟩
  have hd : Disjoint q (q.image (fun b => -b)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hm
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
    exact s.asymmetric (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hx).1
  rw [he,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ (fun _ _ e =>
    neg_injective e),two_mul]

def perpColumn (d : F.Data) (a : F.P) (i : d.signedPerp a) :=
  d.signedVector ⟨i.val,(Finset.mem_filter.mp i.property).1⟩

theorem perpColumn_weight (d : F.Data) (i : d.signedPerp a) :
    F.T.Weight i.val (d.perpColumn a i) := d.signedVector_weight ⟨_,_⟩

theorem perpColumn_ne (d : F.Data) (i : d.signedPerp a) :
    d.perpColumn a i ≠ 0 := d.signedVector_ne ⟨_,_⟩

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

theorem perpColumn_independent (d : F.Data) (a : F.P) : LinearIndependent K (d.perpColumn a) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c he i
  have hh := congrArg (d.weightProj i.val) he
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),map_smul,
    d.weightProj_same (d.perpColumn_weight i)] at hh
  · exact (smul_eq_zero.mp hh).resolve_right (d.perpColumn_ne i)
  intro j _ hj
  rw [map_smul,d.weightProj_other (fun e => hj (Subtype.ext e.symm)) (d.perpColumn_weight j),
    smul_zero]

namespace RootGroups.RootSpaces
variable (h : p.RootSpaces)
include h

theorem rank (ht : F.T.SelfCentralizing) : d.RootRank := by
  classical
  let := G.finite_lie
  have hs : Function.Surjective d.rootEmbedding := by
    rw [← LinearMap.range_eq_top,eq_top_iff]
    intro x _
    apply d.weightProj_induction
    intro b
    let v := d.weightProj b x
    have hv : F.T.Weight b v := d.weightProj_weight b x
    by_cases hn : v = 0
    · rw [show d.weightProj b x = 0 from hn]
      exact Submodule.zero_mem _
    by_cases hb : b = 0
    · subst b
      refine ⟨(⟨v,ht v hv⟩,0),?_⟩
      simp only [rootEmbedding_apply,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,v]
    let i : d.signedRoots := ⟨b,(d.mem_signedRoots _).mpr (h.support _ hb _ hn hv)⟩
    obtain ⟨c,hc⟩ := h.multiple hb (d.signedVector_weight i) (d.signedVector_ne i) hv
    refine ⟨(0,Pi.single i c),?_⟩
    simp only [rootEmbedding_apply,Submodule.coe_zero,zero_add]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
    · exact hc.symm
    intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  exact (LinearMap.finrank_le_finrank_of_surjective hs).trans_eq d.rootCoordinates_rank

omit [Algebra.FiniteType K A] in
theorem perp_span (a : F.P) : d.perpSpace a = Submodule.span K (Set.range (d.perpColumn a)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨b,hb,hv⟩
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hb
    have aux (i : d.signedPerp a) (hw : F.T.Weight i.val v) :
        v ∈ Submodule.span K (Set.range (d.perpColumn a)) := by
      have hs := (Finset.mem_filter.mp i.property).1
      obtain ⟨c,hc⟩ := h.multiple (d.signedRoot_ne ⟨_,hs⟩)
        (d.perpColumn_weight i) (d.perpColumn_ne i) hw
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
    have hs := (d.mem_signedRoots _).mpr (Or.inl hb)
    rcases hv with hw|hw
    · exact aux ⟨b,Finset.mem_filter.mpr ⟨hs,hp⟩⟩ hw
    exact aux ⟨-b,Finset.mem_filter.mpr ⟨signed_neg hs,by rw [neg_pair,hp,neg_zero]⟩⟩ hw
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp i.property
  exact perpSpace_mem hs hp (d.perpColumn_weight i)

theorem perp_rank (a : F.P) :
    Module.finrank K (d.perpSpace a) = 2 * (d.perp d.roots a).card := by
  rw [h.perp_span,finrank_span_eq_card (d.perpColumn_independent a),Fintype.card_coe,
    h.support.signed.perp_count]

theorem flat_rank (a : F.P) :
    Module.finrank K (d.flatSpace a) = Module.finrank K (F.toralKernel a) +
      2 * (d.perp d.roots a).card := by
  let := G.finite_lie
  have hz : F.toralKernel a ⊓ d.perpSpace a = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv,hp⟩
    have he := LinearMap.mem_ker.mp (d.perpSpace_proj_zero a hp)
    rw [d.weightProj_same (F.T.tangent_weight_zero hv.1)] at he
    exact he
  have he := (F.toralKernel a).finrank_sup_add_finrank_inf_eq (d.perpSpace a)
  rwa [hz,finrank_bot,add_zero,h.perp_rank] at he

end RootGroups.RootSpaces
end
end CharTwo.AffineGroup.Flag.Data
