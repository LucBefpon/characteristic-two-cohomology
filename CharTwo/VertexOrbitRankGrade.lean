import CharTwo.VertexOrbitRankGroup

/-!
# Grade minus one at the first active cascade step

For a linear combination of positive root vectors outside the cascade,
the projections of [X,v] at weights of grade -1 for cascade coroots
already detect every coefficient. We use induction on the actual
highest-perpendicular recursion, allowing an empty root system.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
namespace Flag.Data
variable [CharP K 2] [Algebra.FiniteType K A]

def offCascade (d : F.Data) := d.roots \ d.cascade

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem offCascade_card (d : F.Data) : d.offCascade.card = d.N - d.cascade.card :=
  Finset.card_sdiff_of_subset d.recursion.subset

def offVector (d : F.Data) (i : d.offCascade) : G.lie :=
  d.orbitPositive ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem offVector_spec (d : F.Data) (i : d.offCascade) :
    d.offVector i ∈ subgroupLie F.plus ∧ d.offVector i ≠ 0 ∧ F.T.Weight i.val (d.offVector i) :=
  d.orbitPositive_spec _

def offSource (d : F.Data) : (d.offCascade → K) →ₗ[K] G.lie :=
  Fintype.linearCombination K d.offVector

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem offSource_mem (d : F.Data) (w : d.offCascade → K) :
    d.offSource w ∈ subgroupLie F.plus :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (d.offVector_spec i).1

theorem offSource_proj (d : F.Data) (w : d.offCascade → K) (i : d.offCascade) :
    d.weightProj i.val (d.offSource w) = w i • d.offVector i :=
  d.orbit_proj_same Subtype.val_injective (fun i => (d.offVector_spec i).2.2) w i

variable {a b : F.P} {S C : Finset F.P} {w : d.offCascade → K} (p : d.RootGroups)

theorem Grade.tail_zero (g : d.Grade S a) (hc : Cascade d.coroot (d.perp S a) C)
    (hw : ∀ i, w i ≠ 0 → i.val ∈ S) (hb : Lattice.pair b (d.coroot a) = -1) :
    d.weightProj b (G.model.ad (∑ u ∈ C, p.vectors u) (d.offSource w)) = 0 := by
  rw [G.model.ad_symm,map_sum,map_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  obtain ⟨hu',hp⟩ := Finset.mem_filter.mp (hc.subset hu)
  have hv := p.vectors_weight (g.sys.sub hu')
  rw [G.model.ad_symm,offSource,Fintype.linearCombination_apply,map_sum,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : w i = 0
  · rw [hi,zero_smul,map_zero,map_zero]
  have hn : b ≠ -u + i.val := by
    intro he
    have hh := g.nonneg (hw i hi)
    rw [he,add_pair,neg_pair,hp] at hb
    omega
  rw [map_smul,map_smul,d.weightProj_other hn (hv.ad (d.offVector_spec i).2.2),smul_zero]

theorem Grade.head_zero (g : d.Grade S a) (h : ∀ i, w i ≠ 0 → i.val ∈ d.perp S a) :
    G.model.ad (p.vectors a) (d.offSource w) = 0 := by
  rw [offSource,Fintype.linearCombination_apply,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : w i = 0
  · rw [hi,zero_smul,map_zero]
  have hz : G.model.ad (p.vectors a) (d.offVector i) = 0 :=
    g.mixed (h i hi) (by decide : (-1:ℤ) ≠ 0) (by decide : (1:ℤ) ≠ 0)
      (by rw [neg_one_smul,one_smul]; exact
        (p.vectors_weight g.root).ad (d.offVector_spec i).2.2)
  rw [map_smul,hz,smul_zero]

theorem Grade.head_detect (g : d.Grade S a) (ha : a ∈ d.cascade)
    (hw : ∀ i, w i ≠ 0 → i.val ∈ S)
    (he : ∀ b, Lattice.pair b (d.coroot a) = -1 →
      d.weightProj b (G.model.ad (p.vectors a) (d.offSource w)) = 0) :
    ∀ i, w i ≠ 0 → i.val ∈ d.perp S a := by
  intro i hi
  have h := hw i hi
  refine Finset.mem_filter.mpr ⟨h,?_⟩
  by_contra hn
  have hm : i.val ≠ a := fun eq => (Finset.mem_sdiff.mp i.property).2 (eq ▸ ha)
  have hlo := g.nonneg h
  have hhi := g.one h hm
  have h₁ : Lattice.pair i.val (d.coroot a) = 1 := by omega
  have hp := he (-a+i.val) (by rw [add_pair,neg_pair,g.two,h₁]; decide)
  rw [d.weightProj_ad (p.vectors_weight g.root),d.offSource_proj,map_smul,
    p.vectors_eq g.root,G.model.ad_symm] at hp
  exact g.lower_injective (p.root _ g.root) h h₁ (d.offVector_spec i).2.2
    (d.offVector_spec i).2.1 ((smul_eq_zero.mp hp).resolve_left hi)

theorem offSource_detect (hc : Cascade d.coroot S C) (hs : d.Subsystem S)
    (hc' : C ⊆ d.cascade) (hw : ∀ i, w i ≠ 0 → i.val ∈ S)
    (he : ∀ a ∈ C, ∀ b, Lattice.pair b (d.coroot a) = -1 →
      d.weightProj b (G.model.ad (∑ u ∈ C, p.vectors u) (d.offSource w)) = 0) :
    w = 0 := by
  induction hc with
  | empty =>
    funext i
    by_contra hn
    exact Finset.notMem_empty _ (hw i hn)
  | @step S C a high rest ih =>
    let g : d.Grade S a := ⟨hs,high⟩
    have hn : a ∉ C := by
      intro h
      have hh := (Finset.mem_filter.mp (rest.subset h)).2
      rw [g.two] at hh
      contradiction
    have hu : G.model.ad (∑ u ∈ insert a C, p.vectors u) (d.offSource w) =
        G.model.ad (p.vectors a) (d.offSource w) +
          G.model.ad (∑ u ∈ C, p.vectors u) (d.offSource w) := by
      rw [Finset.sum_insert hn,G.model.ad_symm,map_add,G.model.ad_symm _ (p.vectors a),
        G.model.ad_symm (d.offSource w) (∑ u ∈ C, p.vectors u)]
    have hh := g.head_detect p (hc' (Finset.mem_insert_self _ _)) hw (by
      intro b hb
      have h := he a (Finset.mem_insert_self _ _) b hb
      rwa [hu,map_add,g.tail_zero p rest hw hb,add_zero] at h)
    apply ih (hs.perp a) (fun i hi => hc' (Finset.mem_insert_of_mem hi)) hh
    intro u hu' b hb
    have h := he u (Finset.mem_insert_of_mem hu') b hb
    rwa [hu,g.head_zero p hh,zero_add] at h

end Flag.Data
end
end CharTwo.AffineGroup
