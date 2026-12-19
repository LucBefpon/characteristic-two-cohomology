import CharTwo.SymbolContractedGroup
import CharTwo.LocalCoroot

/-!
# Opposite roots from positive parameter vectors

A choice of rank-one Gauss data whose positive parameter vectors
span the positive adjoint weight spaces automatically has this
property for the negative spaces. The differentiated Gauss identity
prevents the negative parameter velocity from vanishing.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}

structure RootFrame (d : F.Data) where
  root : ∀ a ∈ d.roots, d.Root a
  support : d.RootSupport
  spans : ∀ a (ha : a ∈ d.roots) (v : G.lie), F.T.Weight a v →
    ∃ c : K, v = c • (root a ha).plus.vector

namespace RootFrame
variable (p : d.RootFrame)

theorem plus_ne (ha : a ∈ d.roots) : (p.root a ha).plus.vector ≠ 0 := by
  obtain ⟨_,v,_,hv,hw⟩ := (d.positive a).mp ha
  obtain ⟨c,hc⟩ := p.spans a ha v hw
  exact fun he => hv (by rw [hc,he,smul_zero])

variable [Algebra.FiniteType K A]

theorem minus_ne (ha : a ∈ d.roots) : (p.root a ha).minus.vector ≠ 0 := by
  let r := p.root a ha
  intro he
  have hz := d.weightProj_other ((d.positive a).mp ha).1
    (F.T.tangent_weight_zero r.coroot_mem)
  have hw := r.implements.adjoint r.plus.vector_weight
  rw [d.reflection_neg _ ha] at hw
  have hn : a ≠ -a := by
    intro hn
    exact p.support.signed.asymmetric ha (hn ▸ ha)
  change r.minus.vector = 0 at he
  rw [Root.corootTangent,he,map_zero,add_zero,map_add,d.weightProj_other hn hw,
    d.weightProj_same r.plus.vector_weight,zero_add] at hz
  exact p.plus_ne ha hz

theorem minus_spans (a : F.P) (ha : a ∈ d.roots) (v : G.lie) (hw : F.T.Weight (-a) v) :
    ∃ c : K, v = c • (p.root a ha).minus.vector := by
  let r := p.root a ha
  have h (x : G.lie) (hx : F.T.Weight (-a) x) :
      ∃ c : K, localAd r.n x = c • r.plus.vector := by
    apply p.spans a ha
    have hh := r.implements.adjoint hx
    rwa [map_neg,d.reflection_neg a ha,neg_neg] at hh
  obtain ⟨c,hc⟩ := h v hw
  obtain ⟨b,hb⟩ := h _ r.minus.vector_weight
  have hn : b ≠ 0 := by
    intro hn
    rw [hn,zero_smul] at hb
    exact (localAdEquiv r.n).map_ne_zero_iff.mpr (p.minus_ne ha) hb
  refine ⟨c/b,(localAdEquiv r.n).injective ?_⟩
  change localAd r.n v = localAd r.n ((c/b) • r.minus.vector)
  rw [map_smul,hb,smul_smul,div_mul_cancel₀ _ hn,hc]

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem negative_weight {v : G.lie} (hv : v ∈ subgroupLie F.minus) (hn : v ≠ 0)
    (ha : a ≠ 0) (hw : F.T.Weight a v) : d.w₀ a ∈ d.roots := by
  obtain ⟨z,hz,hw₀⟩ := d.longest
  apply (d.positive _).mpr
  refine ⟨d.w₀.map_ne_zero_iff.mpr ha,localAd z v,?_,(localAdEquiv z).map_ne_zero_iff.mpr hn,
    Implements.adjoint hw₀ hw⟩
  intro b hb
  rw [localAd,Hom.tangent_apply]
  apply hv
  intro g hg
  rw [← Hom.point_eval,conjugate_at,inv_inv]
  apply hb
  rw [hz]
  simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hg

include p

theorem opposes : d.Opposes := by
  intro a ha
  let r := p.root a ha
  rw [← map_neg]
  exact negative_weight (r.minus.vector_in fun x => (r.negative x).1) (p.minus_ne ha)
    (neg_ne_zero.mpr ((d.positive _).mp ha).1) r.minus.vector_weight

theorem minus_root {v : G.lie} (hv : v ∈ subgroupLie F.minus) (hn : v ≠ 0)
    (ha : a ≠ 0) (hw : F.T.Weight a v) : -a ∈ d.roots := by
  have he : d.roots.image (fun i => -d.w₀ i) = d.roots := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr p.opposes
    · rw [Finset.card_image_of_injective _ (fun _ _ h => d.w₀.injective (neg_injective h))]
  obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp (he.symm ▸ negative_weight hv hn ha hw :
    d.w₀ a ∈ d.roots.image (fun i => -d.w₀ i))
  have hh : -a = i := by
    apply d.w₀.injective
    rw [map_neg,← hi',neg_neg]
  rwa [hh]

end RootFrame
end
end CharTwo.AffineGroup.Flag.Data
