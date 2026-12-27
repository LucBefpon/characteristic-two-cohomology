import ProjBridgeReduction

/-! For an arbitrary homogeneous prime with a surviving coordinate,
construct the structure sheaf on its original closed locus. Only
nonempty standard opens are indexed in the affine cover. -/
noncomputable section
namespace ProjBridge.ProjectiveSpace
open Char2Atlas MvPolynomial TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveIdeal.fraction nonempty
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 145000

variable {K ι : Type} [Field K] (J : ProjectiveSpace ι K) (k : J.Active)

theorem preirreducible : PreirreducibleSpace ↥J.locus := by
  let i := Classical.arbitrary J.Active
  let := (J.reduced.coordinates i).model_preirreducible
  exact (J.reduction i).isOpenEmbedding.preirreducibleSpace

attribute [local instance] preirreducible

def rings (q : J.locus) := (J.reduced.coordinates k).modelRings (J.reduction k q)

def sheaf := GivenSheaf.concrete (J.rings k)

theorem germ_iff (q : J.locus) (z : J.reduced.functionField k) :
    z ∈ J.rings k q ↔ ∃ (n : ℕ) (f g : MvPolynomial ι K),
      f.IsHomogeneous n ∧ g.IsHomogeneous n ∧ g ∉ q.val.val.asIdeal ∧
      z = aeval (J.coordinates k) f / aeval (J.coordinates k) g := by
  rw [rings,Coordinates.model_mem,J.fraction_iff]
  simp only [zero_add]

def chart (i : J.Active) : Affine (J.rings k) (J.reduced.charts k i) where
  pt := (J.reduction k).symm ∘ (J.reduced.coordinates k).fromChart i
  emb := (J.reduction k).symm.isOpenEmbedding.comp ((J.reduced.coordinates k).chart_embedding i)
  localRing r z := by
    rw [rings,Function.comp_apply,Homeomorph.apply_symm_apply]
    exact ((J.reduced.coordinates k).modelChart i).localRing r z

theorem covers (q : J.locus) : ∃ i, q ∈ (J.chart k i).domain := by
  obtain ⟨i,r,he⟩ := (J.reduced.coordinates k).model_cover (J.reduction k q)
  exact ⟨i,r,(congrArg (J.reduction k).symm he).trans ((J.reduction k).symm_apply_apply q)⟩

def cover : (J.sheaf k).Cover (J.reduced.charts k) :=
  GivenSheaf.of_charts (J.chart k) (J.covers k)

theorem stalks : (J.sheaf k).stalks = J.rings k :=
  GivenSheaf.recover (representatives (J.chart k) (J.covers k))

theorem chart_point (i : J.Active) (r : PrimeSpectrum (J.reduced.charts k i)) :
    ((J.cover k).charts i).pt r = (J.reduction k).symm ((J.reduced.coordinates k).fromChart i r) := by
  let e : PrimeSpectrum (J.reduced.charts k i) ≃ₜ (J.chart k i).domain :=
    (J.chart k i).emb.isEmbedding.toHomeomorph
  let u := ((J.cover k).patch i).homeo ((J.cover k).onto i)
  have he : e.symm (u.symm r) = r := u.apply_symm_apply r
  exact congrArg Subtype.val (e.symm.injective (he.trans (e.symm_apply_apply r).symm))

theorem chart_domain (i : J.Active) (q : J.locus) :
    q ∈ ((J.cover k).charts i).domain ↔ X i.val ∉ q.val.val.asIdeal := by
  have test : X i ∉ (J.reduction k q).val.val.asIdeal ↔ X i.val ∉ q.val.val.asIdeal := by
    change J.keep (X i) ∉ q.val.val.asIdeal ↔ _
    rw [J.keep_X]
  rw [← test]
  change _ ↔ J.reduction k q ∈ {u | X i ∉ u.val.val.asIdeal}
  rw [← (J.reduced.coordinates k).chart_range i]
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨r,by rw [J.chart_point,Homeomorph.apply_symm_apply]⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,by rw [J.chart_point,hr,Homeomorph.symm_apply_apply]⟩

theorem overlaps : (J.reduced.coordinates k).Overlaps (J.cover k) := by
  intro i j
  let p := J.reduced.coordinates k
  let a := J.cover k
  have test (r : PrimeSpectrum (J.reduced.charts k i)) :
      (a.charts i).pt r ∈ (a.charts j).domain ↔ p.ratioElem i j ∉ r.asIdeal := by
    rw [J.chart_domain,J.chart_point]
    have hv (q : J.locus) : X j.val ∈ q.val.val.asIdeal ↔ X j ∈ (J.reduction k q).val.val.asIdeal := by
      change _ ↔ J.keep (X j) ∈ q.val.val.asIdeal
      rw [J.keep_X]
    rw [hv,Homeomorph.apply_symm_apply,p.fromChart_X]
  apply le_antisymm
  · rintro _ ⟨⟨r,rfl⟩,hr⟩
    exact (a.charts i).mem_basic.mpr ((test r).mp hr)
  · rintro _ ⟨r,hr,rfl⟩
    exact ⟨(a.charts i).mem_domain r,(test r).mpr hr⟩

end ProjBridge.ProjectiveSpace
end
