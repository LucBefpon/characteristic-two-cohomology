import TargetBridgeOpenProduct

/-!
The affine-target property in the released LRS model. For an arbitrary
source, global coordinates determine a unique morphism into a spectrum.
Consequently tensor products of affine rings represent products for every
locally ringed source. No affine cover of that source is assumed.
-/
namespace TargetBridge.Spec
open TopologicalSpace PrimeSpectrum LRS IsLocalRing Algebra.TensorProduct CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K Z R A : Type} [Field K] [TopologicalSpace Z] {L : LRS K Z}
    [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]

def coordinates (f : Hom L (Spec K R)) : R →ₐ[K] L.obj ⊤ :=
  (f.pull ⊤).comp (chart K R).coord

theorem coordinates_germ (f : Hom L (Spec K R)) (z : Z) (r : R) :
    L.germ (U := ⊤) (y := z) trivial (coordinates f r) =
      f.map z (Chart.atCoord K (f.pt z) r) :=
  f.pull_germ z (U := ⊤) trivial ((chart K R).coord r)

theorem coordinates_injective : Function.Injective (coordinates (L := L) (R := R)) := by
  intro f g e
  apply (chart K R).hom_ext (fun _ => trivial) (fun _ => trivial)
  intro z r
  exact (coordinates_germ f z r).symm.trans
    ((congrArg (L.germ (U := ⊤) (y := z) trivial) (DFunLike.congr_fun e r)).trans
      (coordinates_germ g z r))

theorem coordinates_comp (f : Hom L (Spec K R)) (v : A →ₐ[K] R) :
    coordinates ((Spec.map v).comp f) = (coordinates f).comp v := by
  apply AlgHom.ext
  intro r
  apply L.ext
  intro z _
  exact (coordinates_germ _ z r).trans
    ((congrArg (f.map z) (Spec.map_coord v (f.pt z) r)).trans
      (coordinates_germ f z (v r)).symm)

/-- Contract the maximal ideal of each stalk. The unit locus of a section
is open, and the resulting lifts to stalks are regular by the fraction
criterion for maps into a chart. -/
theorem coordinates_surjective : Function.Surjective (coordinates (L := L) (R := R)) := by
  intro u
  let v (z : Z) := (L.germ (U := ⊤) (y := z) trivial).comp u
  let p (z : Z) := comap (v z).toRingHom (closedPoint (L.stalk z))
  have unit (z : Z) (r : R) : IsUnit (v z r) ↔ r ∉ (p z).asIdeal := by
    change IsUnit (v z r) ↔ ¬¬IsUnit (v z r)
    exact not_not.symm
  have hp : Continuous p := by
    apply continuous_def.mpr
    intro V hV
    apply isOpen_iff_forall_mem_open.mpr
    intro z hz
    obtain ⟨_,⟨r,rfl⟩,m,h⟩ :=
      isTopologicalBasis_basic_opens.exists_subset_of_mem_open (show p z ∈ V from hz) hV
    obtain ⟨W,n,i,hw⟩ := L.unit_near (U := ⊤) (y := z) trivial (u r) ((unit z r).mpr m)
    refine ⟨W,?_,W.isOpen,n⟩
    intro y hy
    apply h
    apply (unit y r).mp
    have he := hw.map (L.germ hy)
    rw [L.germ_res] at he
    exact he
  let c := chart K R
  have lift (z : Z) : ∃ a : (Spec K R).stalk (p z) →ₐ[K] L.stalk z,
      IsLocalHom a ∧ ∀ r, a (c.eval ⟨p z,trivial⟩ r) = v z r :=
    (lift_local (c.eval ⟨p z,trivial⟩) (v z) (p z) (c.loc _) (unit z)).exists
  choose a ha using lift
  let f : Hom L (Spec K R) := {
    pt := p
    cont := hp
    map := a
    loc z := (ha z).1
    regular := by
      apply regular_of_coords c.coord u _ _ (fun _ => trivial)
      · exact fun z => (ha z).2
      intro z t
      obtain ⟨r,b,hb,e⟩ := c.present ⟨p z,trivial⟩ t
      exact ⟨r,b,(c.unit _ _).mpr hb,e⟩ }
  refine ⟨f,AlgHom.ext fun r => ?_⟩
  apply L.ext
  exact fun z _ => (coordinates_germ f z r).trans ((ha z).2 r)

theorem coordinates_bijective : Function.Bijective (coordinates (L := L) (R := R)) :=
  ⟨coordinates_injective,coordinates_surjective⟩

/-- The actual affine tensor square, including non-affine LRS sources. -/
theorem tensor_universal (l : Hom L (Spec K R)) (r : Hom L (Spec K A)) :
    ∃! t : Hom L (Spec K (R ⊗[K] A)),
      (Spec.map (includeLeft (S := K))).comp t = l ∧ (Spec.map includeRight).comp t = r := by
  obtain ⟨t,ht⟩ := coordinates_surjective (productMap (coordinates l) (coordinates r))
  refine ⟨t,⟨coordinates_injective ?_,coordinates_injective ?_⟩,?_⟩
  · rw [coordinates_comp,ht]
    exact AlgHom.ext (product_left _ _)
  · rw [coordinates_comp,ht]
    exact AlgHom.ext (product_right _ _)
  rintro k ⟨hl,hr⟩
  apply coordinates_injective
  rw [ht]
  apply Algebra.TensorProduct.ext
  · rw [←coordinates_comp,hl]
    exact (AlgHom.ext (product_left _ _)).symm
  · change (coordinates k).comp (includeRight : A →ₐ[K] R ⊗[K] A) =
      (productMap (coordinates l) (coordinates r)).comp includeRight
    rw [←coordinates_comp,hr]
    exact (AlgHom.ext (product_right _ _)).symm

#print axioms coordinates_bijective
#print axioms coordinates_comp
#print axioms tensor_universal

end
end TargetBridge.Spec
