import EveAffineBased

/-!
For an open immersion the constructed comparison has the expected image
and is a topological open embedding. Its stalk maps are surjective even
when the ambient Binary product has no affine neighborhoods.
-/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.OrbitOpen QuotAtlas Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {K Z Y D R A B S : Type} [Field K] [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace D] {L : LRS K Z} {P : LRS K Y} {M : LRS K D}
    [CommRing R] [Algebra K R] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S]

/-- The chart constructed from an affine open immersion reads back the
original map, including its maps on stalks. -/
theorem LRS.Hom.IsOpenImmersion.asChart_id {f : Hom (Spec K B) P} (hf : f.IsOpenImmersion) :
    hf.asChart.fromSpec (AlgHom.id K B) = f := by
  apply hf.asChart.hom_ext (hf.asChart.from_mem _) (fun q => ⟨q,rfl⟩)
  exact fun q r => (hf.asChart.from_coord _ q r).trans (hf.coords_germ q r).symm

theorem Chart.through_immersion {V : Opens Z} (c : Chart L B V) {i : Hom L P}
    (hi : i.IsOpenImmersion) (v : B →ₐ[K] S) :
    (hi.comp c.immersion).asChart.fromSpec v = i.comp (c.fromSpec v) := by
  have e := (hi.comp c.immersion).asChart.map_comp (AlgHom.id K B) v
  rw [Hom.IsOpenImmersion.asChart_id] at e
  exact e.symm.trans (congrArg (Hom.comp i) (c.map_comp (AlgHom.id K B) v))

namespace OpenProduct

variable (G : AffineGroup K A) {U : Set R} (b : Binary P (Spec K A) M)
    {i : Hom (openSpec K (zariski U)) P} (hi : i.IsOpenImmersion)

/-- The comparison on a source rectangle is exactly the rectangle of
the transported chart, even as a map on germs. -/
theorem comparison_rectangle {V : Opens (zariski U)}
    (c : Chart (openSpec K (zariski U)) B V) :
    (comparison G b i).comp ((product G U).rectangle c (Spec.chart K A)) =
      b.rectangle (hi.comp c.immersion).asChart (Spec.chart K A) := by
  let d := Spec.chart K A
  let v : B →ₐ[K] B ⊗[K] A := includeLeft
  let w : A →ₐ[K] B ⊗[K] A := includeRight
  let t := (product G U).rectangle c d
  have l : (fst G U).comp t = c.fromSpec v := (product G U).left _ _
  have r : (snd G U).comp t = d.fromSpec w := (product G U).right _ _
  unfold comparison
  rw [Binary.lift_test]
  change b.pair (i.comp ((fst G U).comp t)) ((snd G U).comp t) = _
  rw [l,r,←c.through_immersion hi]
  rfl

theorem comparison_range :
    Set.range (comparison G b i).pt = b.fst.pt ⁻¹' (hi.image : Set Y) := by
  ext m
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(fst G U).pt x,congrArg (fun u => Hom.pt u x) (comparison_spec G b i).1.symm⟩
  rintro ⟨x,hx⟩
  obtain ⟨B,_,_,V,h,⟨c⟩⟩ := openSpec.hasCharts K (zariski U) x
  obtain ⟨p,hp⟩ := (show x ∈ c.immersion.image from c.image_open.ge h)
  have mem : m ∈ b.dom (U := (hi.comp c.immersion).image) (V := ⊤) :=
    ⟨⟨p,(congrArg i.pt hp).trans hx⟩,trivial⟩
  obtain ⟨q,hq⟩ := (b.rectangle_range (hi.comp c.immersion).asChart
    (Spec.chart K A)).symm.subset mem
  exact ⟨_,(congrArg (fun u => Hom.pt u q) (comparison_rectangle G b hi c)).trans hq⟩

/-- A chart through the first projection covers the point by its product
with the full affine group. -/
theorem on_rectangle {V : Opens (zariski U)} (c : Chart (openSpec K (zariski U)) B V)
    (x : zariski (overGroup G U)) (h : (fst G U).pt x ∈ V) :
    ∃ q, ((product G U).rectangle c (Spec.chart K A)).pt q = x :=
  ((product G U).rectangle_range c (Spec.chart K A)).symm.subset ⟨h,trivial⟩

include hi in
theorem comparison_injective : Function.Injective (comparison G b i).pt := by
  intro x y h
  have e (z) : b.fst.pt ((comparison G b i).pt z) = i.pt ((fst G U).pt z) :=
    congrArg (fun t => Hom.pt t z) (comparison_spec G b i).1
  have hxy : (fst G U).pt x = (fst G U).pt y :=
    hi.emb.injective ((e x).symm.trans ((congrArg b.fst.pt h).trans (e y)))
  obtain ⟨B,_,_,V,m,⟨c⟩⟩ := openSpec.hasCharts K (zariski U) ((fst G U).pt x)
  obtain ⟨p,rfl⟩ := on_rectangle G c x m
  obtain ⟨q,rfl⟩ := on_rectangle G c y (hxy ▸ m)
  have inj := b.rectangle_injective (hi.comp c.immersion).asChart (Spec.chart K A)
  rw [←comparison_rectangle G b hi c] at inj
  exact congrArg ((product G U).rectangle c (Spec.chart K A)).pt (inj h)

include hi in
theorem comparison_emb : Topology.IsOpenEmbedding (comparison G b i).pt := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (comparison G b i).cont (comparison_injective G b hi)
  intro W hW
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨B,_,_,V,m,⟨c⟩⟩ := openSpec.hasCharts K (zariski U) ((fst G U).pt x)
  obtain ⟨q,rfl⟩ := on_rectangle G c x m
  let t := (product G U).rectangle c (Spec.chart K A)
  have emb := b.rectangle_emb (hi.comp c.immersion).asChart (Spec.chart K A)
  rw [←comparison_rectangle G b hi c] at emb
  refine ⟨((comparison G b i).comp t).pt '' (t.pt ⁻¹' W),?_,
    emb.isOpenMap _ (hW.preimage t.cont),⟨q,hx,rfl⟩⟩
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨t.pt p,hp,rfl⟩

include hi in
theorem comparison_stalk_surjective (x : zariski (overGroup G U)) :
    Function.Surjective ((comparison G b i).map x) := by
  obtain ⟨B,_,_,V,m,⟨c⟩⟩ := openSpec.hasCharts K (zariski U) ((fst G U).pt x)
  obtain ⟨q,rfl⟩ := on_rectangle G c x m
  let t := (product G U).rectangle c (Spec.chart K A)
  have ht : t.IsOpenImmersion := (product G U).rectangle_immersion c (Spec.chart K A)
    (fun z _ => openSpec.hasCharts K _ z)
  have surj := b.rectangle_surj (hi.comp c.immersion).asChart (Spec.chart K A) q
  rw [←comparison_rectangle G b hi c] at surj
  intro s
  obtain ⟨a,ha⟩ := surj (t.map q s)
  exact ⟨a,(ht.iso q).1 ha⟩

#print axioms comparison_rectangle
#print axioms comparison_range
#print axioms comparison_emb
#print axioms comparison_stalk_surjective

end OpenProduct
end
end TargetBridge
