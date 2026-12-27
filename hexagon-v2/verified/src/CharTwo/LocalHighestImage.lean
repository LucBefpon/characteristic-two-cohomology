import CharTwo.LocalHighestKernel

/-!
# The image in the five highest-root grades

The non-toral part of the image has a basis indexed by degree-one
roots, together with the highest coroot tangent and, precisely when
the differential of the highest root is nonzero, the bottom vector.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {I : Type}
    {p : d.RootGroups} {a b : F.P} {x : G.lie}

namespace RootGroups

def oddVector (p : d.RootGroups) (a : F.P) (i : ↥(d.firstRoots a)) : G.lie :=
  G.model.ad (p.vectors a) (p.root i.val (Finset.mem_filter.mp i.property).1).plus.vector

def oddImage (p : d.RootGroups) (a : F.P) := Submodule.span K (Set.range (p.oddVector a))

def mainImage (p : d.RootGroups) (ha : a ∈ d.roots) :=
  p.oddImage a ⊔ K ∙ (p.root a ha).corootTangent

theorem odd_weight (p : d.RootGroups) (ha : a ∈ d.roots) (i : ↥(d.firstRoots a)) :
    F.T.Weight (-a + i.val) (p.oddVector a i) :=
  (p.vectors_weight ha).ad (Parameter.vector_weight _)

theorem odd_grade (p : d.RootGroups) (ha : a ∈ d.roots) :
    p.oddImage a ≤ d.grades a (· = -1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact d.grade_mem (p.odd_weight ha i) (by
    rw [add_pair,neg_pair,(d.reflection _ ha).1,(Finset.mem_filter.mp i.property).2]
    decide)

theorem main_le (p : d.RootGroups) (ha : a ∈ d.roots) :
    p.mainImage ha ≤ (p.operatorAt ha).image := by
  apply sup_le _ ((Submodule.span_singleton_le_iff_mem _ _).mpr (p.coroot_in ha))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨(p.root _ (Finset.mem_filter.mp i.property).1).plus.vector,rfl⟩

theorem main_grade (p : d.RootGroups) (ha : a ∈ d.roots) :
    p.mainImage ha ≤ d.aboveBottom a := by
  refine sup_le ((p.odd_grade ha).trans (d.grades_mono (by intro m hm;omega))) ?_
  rw [Submodule.span_singleton_le_iff_mem]
  exact d.grade_mem (F.T.tangent_weight_zero (Root.coroot_mem _)) (by rw [zero_pair];decide)

theorem main_proj_zero (p : d.RootGroups) (ha : a ∈ d.roots) (hx : x ∈ p.mainImage ha) :
    d.weightProj 0 x ∈ K ∙ (p.root _ ha).corootTangent := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_add,(p.odd_grade ha hv) 0 (by rw [zero_pair];decide),zero_add,map_smul,
    d.weightProj_same (F.T.tangent_weight_zero (Root.coroot_mem _))]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end RootGroups

namespace Grade
variable (g : d.Grade d.roots a) (h : p.RootSpaces)
include g h

theorem odd_ne (i : ↥(d.firstRoots a)) : p.oddVector a i ≠ 0 := by
  obtain ⟨hb,hp⟩ := Finset.mem_filter.mp i.property
  rw [RootGroups.oddVector,p.vectors_eq g.root,G.model.ad_symm]
  exact g.lower_injective _ hb hp (Parameter.vector_weight _) (h.plus_nonzero _)

theorem odd_independent : LinearIndependent K (p.oddVector a) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (d.weightProj (-a + i.val)) hc
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),map_smul,
    d.weightProj_same (p.odd_weight g.root i),map_zero] at he
  · exact (smul_eq_zero.mp he).resolve_right (g.odd_ne h i)
  intro j _ hj
  rw [map_smul,d.weightProj_other (fun e => hj (Subtype.ext (add_left_cancel e.symm)))
    (p.odd_weight g.root j),smul_zero]

theorem odd_count : Module.finrank K (p.oddImage a) = (d.firstRoots a).card :=
  (finrank_span_eq_card (g.odd_independent h)).trans (Fintype.card_coe _)

theorem main_count [Fintype I] (B : d.CorootBasis I) :
    Module.finrank K (p.mainImage g.root) = (d.firstRoots a).card + 1 := by
  let := G.finite_lie
  have hn : (p.root _ g.root).corootTangent ∉ p.oddImage a := by
    intro he
    have hh := (p.odd_grade g.root he) 0 (by rw [zero_pair];decide)
    rw [d.weightProj_same (F.T.tangent_weight_zero (Root.coroot_mem _))] at hh
    exact B.coroot_nonzero _ h.support g.high hh
  rw [RootGroups.mainImage,Submodule.finrank_sup_span_singleton hn,g.odd_count h]

theorem bottom_outside : p.vectors a ∉ p.mainImage g.root := by
  intro hx
  have hh := (p.main_grade g.root hx) (-a) (by rw [neg_pair,g.two];decide)
  rw [d.weightProj_same (p.vectors_weight g.root)] at hh
  exact h.vector_ne g.root hh

theorem main_contains (hb : b ≠ 0) (hx : F.T.Weight b x) :
    G.model.ad (p.vectors a) x ∈ p.mainImage g.root := by
  by_cases hz : x = 0
  · rw [hz,map_zero]
    exact Submodule.zero_mem _
  rcases h.support _ hb _ hz hx with hp|hn
  · obtain ⟨c,rfl⟩ := h.plus _ hp _ hx
    rw [map_smul]
    apply Submodule.smul_mem
    rcases g.partition hp with he|he|he
    · subst b
      rw [p.vectors_eq g.root,Root.coroot_bracket _ g.root]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨_,he⟩,rfl⟩)
    rw [g.perp_zero p he (Parameter.vector_weight _)]
    exact Submodule.zero_mem _
  rw [p.commute_negative h.support g.high hn (by rw [neg_neg];exact hx)]
  exact Submodule.zero_mem _

end Grade
end
end CharTwo.AffineGroup.Flag.Data
