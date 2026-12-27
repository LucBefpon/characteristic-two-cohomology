import EveAffineImage

/-!
The comparison has split surjections on stalks. Injectivity at the image
is equivalent to having one affine test through that point which is
injective on the corresponding stalk. In particular locally affine ambient
products work. None of these extra conditions occur in target_test_iff.
-/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.OrbitOpen QuotAtlas IsLocalRing
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K Y Z D R A B S : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace D] {P : LRS K Y} {Q : LRS K Z} {M : LRS K D}
    [CommRing R] [Algebra K R] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S]

namespace Binary
variable {U : Opens Y} {V : Opens Z} (b : Binary P Q M)
    (c : Chart P R U) (d : Chart Q B V)

/-- Lift the tensor coordinates at q to a local algebra section of the
rectangle stalk map. -/
theorem rectangle_split (q : PrimeSpectrum (R ⊗[K] B)) :
    ∃ j : (Spec K (R ⊗[K] B)).stalk q →ₐ[K] M.stalk ((b.rectangle c d).pt q),
      IsLocalHom j ∧ Function.RightInverse j ((b.rectangle c d).map q) := by
  let f := (b.rectangle c d).map q
  let v := (M.germ (b.landing c d q)).comp (b.coords c d)
  let e := Chart.atCoord K q
  have he : letI := e.toRingHom.toAlgebra
      IsLocalization.AtPrime (Localization.AtPrime q.asIdeal) q.asIdeal :=
    (Spec.chart K (R ⊗[K] B)).loc ⟨q,trivial⟩
  obtain ⟨j,⟨hj,eq⟩,_⟩ := lift_local e v q he (fun r => b.coords_unit c d q r)
  have inv : f.toRingHom.comp j.toRingHom = RingHom.id (Localization.AtPrime q.asIdeal) := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    exact RingHom.ext fun r => (congrArg f (eq r)).trans (b.coords_pull c d q r)
  exact ⟨j,hj,fun s => DFunLike.congr_fun inv s⟩

/-- An arbitrary affine test with an injective stalk map suffices.
Localize its source at the given prime so the entire test lands in the
rectangle before using the affine factorization theorem. -/
theorem rectangle_stalk_of_probe (q : PrimeSpectrum (R ⊗[K] B))
    (t : Hom (Spec K S) M) (p : PrimeSpectrum S) (hp : t.pt p = (b.rectangle c d).pt q)
    (ht : Function.Injective (t.map p)) : Function.Injective ((b.rectangle c d).map q) := by
  let a := Spec.chart K S
  let x : (⊤ : Opens (PrimeSpectrum S)) := ⟨p,trivial⟩
  let v := a.probe x
  let r := closedPoint ((Spec K S).stalk p)
  have vr : v.pt r = p := a.probe_point x
  have tr : (t.comp v).pt r = (b.rectangle c d).pt q := (congrArg t.pt vr).trans hp
  have inj : Function.Injective ((t.comp v).map r) := by
    have ht' : Function.Injective (t.map (v.pt r)) := vr.symm ▸ ht
    exact (a.probe_injective x).comp ht'
  have m : (t.comp v).pt r ∈ b.dom (U := U) (V := V) := tr.symm ▸ b.landing c d q
  obtain ⟨u,hu,_⟩ := (b.rectangle_tests c d (t.comp v)).mp fun z =>
    ((specializes_closedPoint z).map (t.comp v).cont).mem_open
      (b.dom (U := U) (V := V)).isOpen m
  have ur : u.pt r = q := b.rectangle_injective c d ((congrArg (fun k => Hom.pt k r) hu).trans tr)
  exact ur ▸ Hom.injective_of_comp hu r inj

end Binary

namespace OpenProduct
variable (G : AffineGroup K A) {U : Set R} (b : Binary P (Spec K A) M)
    {i : Hom (openSpec K (zariski U)) P} (hi : i.IsOpenImmersion)

include hi in
theorem comparison_stalk_split (x : zariski (overGroup G U)) :
    ∃ j : (openSpec K (zariski (overGroup G U))).stalk x →ₐ[K]
        M.stalk ((comparison G b i).pt x),
      IsLocalHom j ∧ Function.RightInverse j ((comparison G b i).map x) := by
  obtain ⟨B,_,_,V,m,⟨c⟩⟩ := openSpec.hasCharts K (zariski U) ((fst G U).pt x)
  obtain ⟨q,rfl⟩ := on_rectangle G c x m
  let t := (product G U).rectangle c (Spec.chart K A)
  have ht : t.IsOpenImmersion := (product G U).rectangle_immersion c (Spec.chart K A)
    (fun z _ => openSpec.hasCharts K _ z)
  have split := b.rectangle_split (hi.comp c.immersion).asChart (Spec.chart K A) q
  rw [←comparison_rectangle G b hi c] at split
  obtain ⟨j,hj,h⟩ := split
  refine ⟨j.comp (t.map q),⟨fun _ hs => (t.loc q).map_nonunit _ (hj.map_nonunit _ hs)⟩,?_⟩
  exact fun s => (ht.iso q).1 (h (t.map q s))

include hi in
theorem comparison_stalk_injective_iff (x : zariski (overGroup G U)) :
    Function.Injective ((comparison G b i).map x) ↔
      ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (t : Hom (Spec K S) M)
        (p : PrimeSpectrum S), t.pt p = (comparison G b i).pt x ∧ Function.Injective (t.map p) := by
  constructor
  · intro h
    obtain ⟨B,_,_,V,m,⟨c⟩⟩ := openSpec.hasCharts K (zariski (overGroup G U)) x
    obtain ⟨q,rfl⟩ := (show x ∈ c.immersion.image from c.image_open.ge m)
    exact ⟨B,_,_,(comparison G b i).comp (c.fromSpec (AlgHom.id K B)),q,rfl,
      (c.immersion.iso q).1.comp h⟩
  rintro ⟨S,_,_,t,p,hp,ht⟩
  obtain ⟨B,_,_,V,m,⟨c⟩⟩ := openSpec.hasCharts K (zariski U) ((fst G U).pt x)
  obtain ⟨q,rfl⟩ := on_rectangle G c x m
  have e := comparison_rectangle G b hi c
  exact Hom.injective_of_comp e q
    (b.rectangle_stalk_of_probe _ _ q t p (hp.trans (congrArg (fun k => Hom.pt k q) e)) ht)

/-- Only the inverse image of the embedded open matters. -/
theorem comparison_open_iff :
    (comparison G b i).IsOpenImmersion ↔
      ∀ y : D, b.fst.pt y ∈ hi.image →
        ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (t : Hom (Spec K S) M)
          (p : PrimeSpectrum S), t.pt p = y ∧ Function.Injective (t.map p) := by
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := (comparison_range G b hi).symm.subset hy
    exact (comparison_stalk_injective_iff G b hi x).mp (h.iso x).1
  intro h
  refine ⟨comparison_emb G b hi,fun x => ⟨?_,comparison_stalk_surjective G b hi x⟩⟩
  exact (comparison_stalk_injective_iff G b hi x).mpr
    (h _ ((comparison_range G b hi).subset ⟨x,rfl⟩))

include hi in
theorem comparison_open_of_charts (hM : HasCharts M) : (comparison G b i).IsOpenImmersion := by
  apply (comparison_open_iff G b hi).mpr
  intro y _
  obtain ⟨S,_,_,V,m,⟨c⟩⟩ := hM y
  obtain ⟨p,rfl⟩ := (show y ∈ c.immersion.image from c.image_open.ge m)
  exact ⟨S,_,_,c.fromSpec (AlgHom.id K S),p,rfl,(c.immersion.iso p).1⟩

#print axioms Binary.rectangle_split
#print axioms Binary.rectangle_stalk_of_probe
#print axioms comparison_stalk_split
#print axioms comparison_stalk_injective_iff
#print axioms comparison_open_iff
#print axioms comparison_open_of_charts

end OpenProduct
end
end TargetBridge
