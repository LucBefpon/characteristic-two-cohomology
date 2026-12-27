import ProjBridgeModel
import ProjBridgeDiagonal

/-! Identify a given target with the projective locus on all points.
The function field and each chart map are kept fixed. -/
noncomputable section
namespace ProjBridge
open Char2Atlas TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    [Nonempty ι] (p : Coordinates T) (a : P.Cover T)

theorem stalk_injective (h : p.Overlaps a) : Function.Injective P.stalks := by
  let := p.preirreducible a h
  let := local_of_cover a.charts a.cover
  intro x y he
  have hy : Center P.stalks (P.stalks x).val.toRingHom (RingHom.id E) y := by
    rw [he]
    exact Center.self _ _
  exact (p.separated a h).unique_center a.cover Subtype.val_injective (Center.self _ _) hy

namespace Coordinates

theorem model_injective : Function.Injective p.modelRings := by
  rw [← p.structure_stalks]
  exact stalk_injective p p.modelCover p.model_overlaps

omit [Nonempty ι] in
theorem chart_stalk (i : ι) (r : PrimeSpectrum (T i)) :
    P.stalks ((a.charts i).pt r) = p.modelRings (p.fromChart i r) := by
  ext z
  exact ((a.charts i).localRing r z).trans ((p.modelChart i).localRing r z).symm

omit [Nonempty ι] in
include a in
theorem model_point (x : Y) : ∃ q : p.Model, P.stalks x = p.modelRings q := by
  obtain ⟨i,r,rfl⟩ := a.cover x
  exact ⟨_,p.chart_stalk a i r⟩

def toModel (x : Y) : p.Model := (p.model_point a x).choose

omit [Nonempty ι] in
theorem toModel_stalk (x : Y) : P.stalks x = p.modelRings (p.toModel a x) :=
  (p.model_point a x).choose_spec

theorem toModel_chart (i : ι) (r : PrimeSpectrum (T i)) :
    p.toModel a ((a.charts i).pt r) = p.fromChart i r :=
  p.model_injective ((p.toModel_stalk a _).symm.trans (p.chart_stalk a i r))

theorem toModel_surjective : Function.Surjective (p.toModel a) := by
  intro q
  obtain ⟨i,r,rfl⟩ := p.model_cover q
  exact ⟨_,p.toModel_chart a i r⟩

theorem toModel_continuous : Continuous (p.toModel a) := by
  rw [continuous_def]
  intro W hw
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨i,r,rfl⟩ := a.cover x
  refine ⟨(a.charts i).pt '' (p.fromChart i ⁻¹' W),?_,
    (a.charts i).emb.isOpenMap _ (hw.preimage (p.chart_continuous i)),?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    change p.toModel a ((a.charts i).pt s) ∈ W
    rw [p.toModel_chart]
    exact hs
  · refine ⟨r,?_,rfl⟩
    change p.fromChart i r ∈ W
    rw [← p.toModel_chart a]
    exact hx

theorem toModel_open : IsOpenMap (p.toModel a) := by
  intro W hw
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,r,rfl⟩ := a.cover x
  refine ⟨p.fromChart i '' ((a.charts i).pt ⁻¹' W),?_,
    p.chart_open i _ (hw.preimage (a.charts i).emb.continuous),r,hx,(p.toModel_chart a i r).symm⟩
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨_,hs,p.toModel_chart a i s⟩

variable (h : p.Overlaps a)

include h in
theorem toModel_injective : Function.Injective (p.toModel a) := by
  intro x y he
  apply stalk_injective p a h
  rw [p.toModel_stalk a x,p.toModel_stalk a y,he]

def homeomorph : Y ≃ₜ p.Model :=
  (Equiv.ofBijective (p.toModel a) ⟨p.toModel_injective a h,p.toModel_surjective a⟩).toHomeomorphOfContinuousOpen
    (p.toModel_continuous a) (p.toModel_open a)

theorem homeomorph_stalk (y : Y) :
    P.stalks y = p.structureSheaf.stalks (p.homeomorph a h y) := by
  rw [p.structure_stalks]
  exact p.toModel_stalk a y

theorem homeomorph_chart (i : ι) (r : PrimeSpectrum (T i)) :
    p.homeomorph a h ((a.charts i).pt r) = (p.modelCover.charts i).pt r := by
  rw [p.structure_point]
  exact p.toModel_chart a i r

end Coordinates
end ProjBridge
end
