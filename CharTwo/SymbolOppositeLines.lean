import CharTwo.SymbolPathAdditive

/-!
# The negative weight spaces of the opposite Borel

Every positive weight line integrates inside the positive Borel.
If the same tangent line occurred in the opposite Borel, uniqueness
of its equivariant parameter would force it into the torus. Transport
by the given longest representative then identifies all negative lines.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a : F.P} {v : G.lie}

namespace Data

theorem positive_signed (ha : a ∈ d.roots) : a ∈ d.signedRoots :=
  (d.mem_signedRoots _).mpr (.inl ha)

theorem negative_signed (ha : a ∈ d.roots) : -a ∈ d.signedRoots :=
  (d.mem_signedRoots _).mpr (.inr (by rwa [neg_neg]))

variable [CharP K 2] [Algebra.FiniteType K A]

theorem inverse_weight [Infinite K] {g : G.Point K} (hg : F.Implements g d.w₀.toLinearMap)
    (hv : F.T.Weight a v) : F.T.Weight (d.w₀.symm a) (localAd g⁻¹ v) := by
  let w := localAd g⁻¹ v
  obtain ⟨S,u,hu,he⟩ := F.T.ad_expansion w
  have hv' : localAd g w = v := by
    rw [show w = localAd g⁻¹ v from rfl,← localAd_mul,mul_inv_cancel,localAd_one]
  have he' : d.weightProj (d.w₀.symm a) w = w := by
    apply (localAdEquiv g).injective
    change localAd g (d.weightProj (d.w₀.symm a) w) = localAd g w
    conv_rhs => rw [hv',← d.weightProj_same hv,← hv',← he,map_sum,map_sum]
    conv_lhs => rw [← he,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hh := hg.adjoint (hu i hi).1
    change F.T.Weight (d.w₀ i) _ at hh
    by_cases h : d.w₀.symm a = i
    · rw [← h] at hi ⊢
      rw [d.weightProj_same (hu _ hi).1]
      have hk := hg.adjoint (hu _ hi).1
      change F.T.Weight (d.w₀ (d.w₀.symm a)) _ at hk
      rw [LinearEquiv.apply_symm_apply] at hk
      rw [d.weightProj_same hk]
    · have hn : a ≠ d.w₀ i := fun heq => h (by rw [heq,LinearEquiv.symm_apply_apply])
      rw [d.weightProj_other h (hu _ hi).1,map_zero,d.weightProj_other hn hh]
  have hu : F.T.Weight (d.w₀.symm a) (d.weightProj (d.w₀.symm a) w) :=
    d.adEig.mp (d.adSplit.weight_proj _ w)
  rwa [he'] at hu

theorem longest_negative [Infinite K] (d : F.Data) (ha : a ∈ d.roots) :
    ∃ u ∈ subgroupLie F.minus, u ≠ 0 ∧ F.T.Weight (d.w₀.symm a) u := by
  obtain ⟨_,w,hw,hn,he⟩ := (d.positive _).mp ha
  obtain ⟨z,hz,hz'⟩ := d.longest
  refine ⟨localAd z⁻¹ w,?_,(localAdEquiv z⁻¹).map_ne_zero_iff.mpr hn,
    inverse_weight (d := d) hz' he⟩
  intro x hx
  rw [localAd,Hom.tangent_apply]
  apply hw
  intro u hu
  rw [← Hom.point_eval,conjugate_at,inv_inv,inv_inv]
  exact hx _ ((hz u).mp hu)

namespace RootRank
variable [IsAlgClosed K] (h : d.RootRank) (hr : d.NoDouble)
include h hr

theorem disjoint (ha : a ∈ d.roots) (hv : v ∈ subgroupLie F.minus) (hw : F.T.Weight a v) :
    v = 0 := by
  obtain ⟨hn,w,hw',hne,hw''⟩ := (d.positive _).mp ha
  obtain ⟨c,hc⟩ := h.spans hn hw'' hne hw
  have hv' : v ∈ subgroupLie F.plus := hc.symm ▸ (subgroupLie F.plus).smul_mem c hw'
  obtain ⟨p,hp,hp'⟩ := h.support.parameter hr (positive_signed ha) F.torus_plus
    F.positive.1.2.1 F.positive.1.1 hv' hw
  obtain ⟨q,hq,hq'⟩ := h.support.parameter hr (positive_signed ha) F.torus_minus
    F.negative.1.2.1 F.negative.1.1 hv hw
  have hm : p.vector ∈ subgroupLie F.T.τ.range := by
    apply p.vector_in
    intro t
    rw [← F.opposite]
    exact ⟨hp' t,by rw [p.unique q h.support hr (positive_signed ha) (hp.trans hq.symm)]; exact hq' t⟩
  rw [hp] at hm
  by_contra he
  exact hn (hw.unique (F.T.tangent_weight_zero hm) he)

theorem opposite_line (ha : a ∈ d.roots) : -d.w₀.symm a ∈ d.roots := by
  obtain ⟨u,hu,hn,hw⟩ := d.longest_negative ha
  exact (h.support _ (d.w₀.symm.map_ne_zero_iff.mpr ((d.positive _).mp ha).1) _ hn hw).resolve_left
    (fun hm => hn (h.disjoint hr hm hu hw))

theorem negative_vector (ha : a ∈ d.roots) :
    ∃ v ∈ subgroupLie F.minus, v ≠ 0 ∧ F.T.Weight (-a) v := by
  have he : d.roots.image (fun i => -d.w₀.symm i) = d.roots := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr (fun _ hi => h.opposite_line hr hi)
    · rw [Finset.card_image_of_injective _ (fun _ _ hu => d.w₀.symm.injective (neg_injective hu))]
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (he.symm ▸ ha :
    a ∈ d.roots.image (fun i => -d.w₀.symm i))
  rw [neg_neg]
  exact d.longest_negative hi

end RootRank
end Data
end
end CharTwo.AffineGroup.Flag
