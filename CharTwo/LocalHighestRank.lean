import CharTwo.LocalHighestImage

/-!
# Highest-root rank and intersection with the middle grade

The image is the degree-minus-one space together with the highest
coroot and the bottom vector if it is hit from the torus. Its
intersection with the whole middle grade is just the coroot line.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {I : Type}
    {p : d.RootGroups} {a : F.P} {x : G.lie}

namespace Grade
variable (g : d.Grade d.roots a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
include g h ht

theorem image_le (M : Submodule K G.lie) (hm : p.mainImage g.root ≤ M)
    (htor : ∀ v ∈ subgroupLie F.T.τ.range, F.T.dChar (-a) v • p.vectors a ∈ M) :
    (p.operatorAt g.root).image ≤ M := by
  rintro _ ⟨v,rfl⟩
  change G.model.ad (p.vectors a) v ∈ M
  rw [← d.adSplit.sum_proj v,map_sum]
  apply Submodule.sum_mem
  intro b _
  have hv := d.weightProj_weight b v
  by_cases hb : b = 0
  · subst b
    have hx := ht _ hv
    rw [show d.adSplit.proj 0 v = d.weightProj 0 v from rfl,G.model.ad_symm,
      F.T.tangent_ad hx (p.vectors_weight g.root)]
    exact htor _ hx
  exact hm (g.main_contains h hb hv)

theorem image_bound :
    (p.operatorAt g.root).image ≤ p.mainImage g.root ⊔ K ∙ p.vectors a :=
  g.image_le h ht _ le_sup_left fun _ _ =>
    Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem image_middle (hx : x ∈ (p.operatorAt g.root).image) (hm : x ∈ d.middle a) :
    x ∈ K ∙ (p.root _ g.root).corootTangent := by
  obtain ⟨v,hv,u,hu,rfl⟩ := Submodule.mem_sup.mp (g.image_bound h ht hx)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  have he := hm (-a) (by rw [neg_pair,g.two];decide)
  rw [map_add,map_smul,d.weightProj_same (p.vectors_weight g.root),
    (p.main_grade g.root hv) (-a) (by rw [neg_pair,g.two];decide),zero_add] at he
  rw [he,add_zero] at hm ⊢
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  have hm' : w ∈ d.middle a := by
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact Submodule.smul_mem _ _ (d.grade_mem (F.T.tangent_weight_zero (Root.coroot_mem _))
      (zero_pair _))
  have hz' : z ∈ d.middle a := (Submodule.add_mem_iff_left _ hm').mp hm
  have he' : z = 0 := by
    apply d.adSplit.zero_of_proj
    intro b
    by_cases hb : Lattice.pair b (d.coroot a) = 0
    · exact (p.odd_grade g.root hz) b (by omega)
    exact hz' b hb
  rw [he',zero_add]
  exact hw

end Grade

namespace CorootBasis
variable (B : d.CorootBasis I) (g : d.Grade d.roots a) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing)

include g h ht

theorem image_odd (he : ¬B.Even a) :
    (p.operatorAt g.root).image = p.mainImage g.root ⊔ K ∙ p.vectors a :=
  le_antisymm (g.image_bound h ht) (sup_le (p.main_le g.root)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (B.vector_image p g.root he)))

variable [Fintype I]

theorem image_even (he : B.Even a) : (p.operatorAt g.root).image = p.mainImage g.root := by
  refine le_antisymm (g.image_le h ht _ le_rfl ?_) (p.main_le g.root)
  intro x hx
  rw [F.T.dChar_neg hx,B.vanishes p he hx,neg_zero,zero_smul]
  exact Submodule.zero_mem _

theorem even_injective (he : B.Even a) {c : K} (hx : x ∈ B.levi p a)
    (hv : c • p.vectors a + x ∈ (p.operatorAt g.root).image) : c = 0 ∧ x = 0 := by
  have hm := B.levi_middle p a hx
  have hh := p.main_grade g.root (B.image_even g h ht he ▸ hv :
    c • p.vectors a + x ∈ p.mainImage g.root)
  have h₀ := hh (-a) (by rw [neg_pair,g.two];decide)
  rw [map_add,map_smul,d.weightProj_same (p.vectors_weight g.root),
    hm (-a) (by rw [neg_pair,g.two];decide),add_zero] at h₀
  rw [h₀,zero_add] at hv
  refine ⟨(smul_eq_zero.mp h₀).resolve_right (h.vector_ne g.root),?_⟩
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (g.image_middle h ht hv hm)
  by_cases hn : k = 0
  · rw [← hk,hn,zero_smul]
  exact (B.coroot_outside g _ h he (by
    rw [← inv_smul_smul₀ hn (p.root a g.root).corootTangent,hk]
    exact Submodule.smul_mem _ _ hx)).elim

theorem rank_even (he : B.Even a) :
    Module.finrank K (p.operatorAt g.root).image = (d.firstRoots a).card + 1 := by
  rw [B.image_even g h ht he,g.main_count h B]

theorem rank_odd (he : ¬B.Even a) :
    Module.finrank K (p.operatorAt g.root).image = (d.firstRoots a).card + 2 := by
  let := G.finite_lie
  rw [B.image_odd g h ht he,Submodule.finrank_sup_span_singleton (g.bottom_outside h),
    g.main_count h B]

end CorootBasis
end
end CharTwo.AffineGroup.Flag.Data
