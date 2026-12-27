import CharTwo.LocalLeviFlag

/-!
# The positive roots of the perpendicular flag

These are computed from the actual tangent space of its Borel.
The immersed weight vector has a nonzero ambient projection.
Its projection belongs to the original positive Borel and has
zero pairing with the selected coroot. Conversely the parameter
velocity at every such root lies in the smaller positive Borel.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b : F.P} {v : G.lie}

namespace LeviInput
variable (L : LeviInput p a)

def roots : Finset (Lattice L.rank) := (d.perp d.roots a).image L.restrict

theorem inj_on : Set.InjOn L.restrict (d.perp d.roots a : Set F.P) :=
  fun _ h _ k => L.injective (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2

theorem root_ne (hb : b ∈ d.perp d.roots a) : L.restrict b ≠ 0 :=
  fun he => ((d.positive b).mp (Finset.mem_filter.mp hb).1).1 (L.inj b (Finset.mem_filter.mp hb).2 he)

theorem no_double (hr : d.NoDouble) : ∀ i ∈ L.roots, i+i ∉ L.roots := by
  intro i hi he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp he
  have hh : c = b+b := L.injective (Finset.mem_filter.mp hc).2
    (by rw [add_pair,(Finset.mem_filter.mp hb).2,zero_add]) (he.trans (map_add _ b b).symm)
  exact hr _ (Finset.mem_filter.mp hb).1 (hh ▸ (Finset.mem_filter.mp hc).1)

theorem roots_card : L.roots.card = (d.perp d.roots a).card :=
  Finset.card_image_iff.mpr L.inj_on

theorem signed_card (hs : d.Signed) :
    (L.roots ∪ L.roots.image (fun x => -x)).card = 2 * (d.perp d.roots a).card := by
  have hd : Disjoint L.roots (L.roots.image (fun x => -x)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hj
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hk
    have hm : -c = b := L.injective (by rw [neg_pair,(Finset.mem_filter.mp hc).2,neg_zero])
      (Finset.mem_filter.mp hb).2 (by rw [map_neg,he])
    exact hs.asymmetric (Finset.mem_filter.mp hc).1 (hm.symm ▸ (Finset.mem_filter.mp hb).1)
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ neg_injective,L.roots_card,
    two_mul]

end LeviInput

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

theorem weightProj_subgroup (d : F.Data) {J : Subgroup (G.Point K)}
    (ht : F.T.τ.range ≤ J) (hv : v ∈ subgroupLie J) (b : F.P) :
    d.weightProj b v ∈ subgroupLie J := by
  obtain ⟨S,w,hw,he⟩ := F.T.ad_expansion_subgroup ht hv
  rw [← he,map_sum]
  apply Submodule.sum_mem
  intro i hi
  by_cases he : b = i
  · rw [he,d.weightProj_same (hw i hi).1]
    exact (hw i hi).2.2
  rw [d.weightProj_other he (hw i hi).1]
  exact Submodule.zero_mem _

theorem significant_proj (d : F.Data) (hv : v ≠ 0) : ∃ b, d.weightProj b v ≠ 0 := by
  by_contra! h
  exact hv (d.weightProj_induction ⊥ h)

namespace LeviInput
variable (L : LeviInput p a)

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem tangent_in (v : L.D.lie) : L.i.tangent v ∈ subgroupLie L.subgroup :=
  (Hull.tangent L.subgroup).le ⟨v,rfl⟩

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem piece_tangent (e : Bool) (v : L.D.lie) :
    L.i.tangent v ∈ subgroupLie (L.half e) ↔ v ∈ subgroupLie (L.piece e) := by
  have he := Hull.tangent_iff L.subgroup (L.piece e) v
  rw [L.incl_piece] at he
  exact he

variable [IsAlgClosed K]

theorem positive (hf : L.Full) (r : d.RootRank) (hr : d.NoDouble)
    (h : p.RootSpaces) (i : Lattice L.rank) :
    i ∈ L.roots ↔ (L.flag hf r hr h).PositiveRoot i := by
  constructor
  · intro hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
    let q := (p.root b (Finset.mem_filter.mp hb).1).plus
    have hv := q.vector_in (B := L.half true) (L.line_half true hb)
    have hn : q.vector ≠ 0 := by
      intro he
      obtain ⟨_,v,_,hn,hw⟩ := (d.positive b).mp (Finset.mem_filter.mp hb).1
      obtain ⟨c,hc⟩ := h.plus _ (Finset.mem_filter.mp hb).1 v hw
      exact hn (hc.trans (by rw [he,smul_zero]))
    obtain ⟨w,hw⟩ := (Hull.tangent _).symm.le (Hull.lie_le (L.half_sub true) hv)
    refine ⟨L.root_ne hb,w,(L.piece_tangent true w).mp (hw.symm ▸ hv),fun e => hn ?_,?_⟩
    · rw [← hw,e,map_zero]
    apply (Hull.torus_weight L.subgroup L.S L.torus_sub).mpr
    rw [hw]
    exact L.restrict_weight q.vector_weight
  rintro ⟨hi,x,hx,hn,hw⟩
  have hn' := (L.i.inj_tangent (Hull.onto _)).ne (show x ≠ 0 from hn)
  rw [map_zero] at hn'
  have hw' := (Hull.torus_weight L.subgroup L.S L.torus_sub).mp hw
  have hv : L.i.tangent x ∈ subgroupLie F.plus :=
    Hull.lie_le (L.half_side true) ((L.piece_tangent _ x).mpr hx)
  obtain ⟨b,hb⟩ := significant_proj d hn'
  have hy := d.weightProj_weight b (L.i.tangent x)
  have he := (L.restrict_weight hy).unique (L.projected hw' b) hb
  have hn'' : b ≠ 0 := by
    intro h₀
    exact hi (he.symm.trans (h₀ ▸ map_zero L.restrict))
  have h₁ := (d.positive b).mpr ⟨hn'',_,d.weightProj_subgroup F.torus_plus hv b,hb,hy⟩
  exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨h₁,L.proj_perp (L.tangent_in x) hb⟩,he⟩

end LeviInput
end
end CharTwo.AffineGroup.Flag.Data
