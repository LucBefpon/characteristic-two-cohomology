import JointEightCharts

/-! Incidence is detected by the coordinate ratios being units in the
actual local rings. This transports principal overlaps through the map. -/
noncomputable section
namespace JointEight
open TopologicalSpace Char2Atlas TargetBridge TargetBridge.LRS ProjBridge
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 120000

variable {K E Y Z ι : Type} [Field K] [Field E] [Algebra K E]
    [TopologicalSpace Y] [TopologicalSpace Z] {P : LRS K Y} {S : GivenSheaf K E Z}
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E] (a : S.Cover T)

theorem point (i : ι) (x : a.dom i) :
    (a.charts i).pt ((a.patch i).pt x) = x.val :=
  congrArg Subtype.val (((a.patch i).homeo (a.onto i)).symm_apply_apply x)

theorem domain (i : ι) : (a.charts i).domain = a.dom i := by
  apply SetLike.ext
  intro z
  constructor
  · rintro ⟨q,rfl⟩
    exact (((a.patch i).homeo (a.onto i)).symm q).property
  · intro hz
    exact ⟨_,point a i ⟨z,hz⟩⟩

theorem basic_iff (i : ι) (x : a.dom i) (t : T i) :
    x.val ∈ (a.charts i).basic t ↔ t ∉ ((a.patch i).pt x).asIdeal := by
  have e := (a.charts i).mem_basic (p := (a.patch i).pt x) (b := t)
  rw [point] at e
  exact e

variable [CharP K 2] {f : Hom P (model a)} (hf : f.IsOpenImmersion) (g : Generic P)
    (hs : Function.Surjective f.pt) (p : Coordinates T) (ho : p.Overlaps a)

include ho in
theorem unit_test (i j : ι) (x : a.dom i) :
    x.val ∈ a.dom j ↔ IsUnit ((modelChart a i).eval x (p.ratioElem i j)) := by
  rw [← domain a j,(modelChart a i).unit]
  have e := p.chart_mem a ho i j ((a.patch i).pt x)
  rw [point] at e
  exact e

attribute [local instance] fraction
variable [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (h : LocallyFT P)

include ho in
theorem transported_test (i j : ι) (x : (cover a hf g hs h).dom i) :
    x.val ∈ (cover a hf g hs h).dom j ↔
      x.val ∈ ((cover a hf g hs h).charts i).basic ((coords a hf g hs p).ratioElem i j) := by
  let z : a.dom i := ⟨f.pt x.val,x.property⟩
  rw [basic_iff _ i x]
  change z.val ∈ a.dom j ↔ _ ∉ ((newChart a hf g hs i).spec x).asIdeal
  erw [← (newChart a hf g hs i).unit, unit_test a p ho i j z, ← f.unit x.val]
  change IsUnit (f.map x.val ((model a).germ z.property ((a.patch i).coord (p.ratioElem i j)))) ↔
    IsUnit (P.germ x.property (((cover a hf g hs h).patch i).coord _))
  erw [ratio_section, f.pull_germ]

include ho in
theorem overlaps : (coords a hf g hs p).Overlaps (cover a hf g hs h) := by
  let b := cover a hf g hs h
  intro i j
  apply le_antisymm
  · rintro y ⟨m,n⟩
    rw [domain b] at m n
    exact (transported_test a hf g hs p ho h i j ⟨y,m⟩).mp n
  · intro y m
    have n := (b.charts i).basic_le _ m
    refine ⟨n,?_⟩
    rw [domain b] at n ⊢
    exact (transported_test a hf g hs p ho h i j ⟨y,n⟩).mpr m

#print axioms domain
#print axioms basic_iff
#print axioms unit_test
#print axioms transported_test
#print axioms overlaps
end JointEight
end
