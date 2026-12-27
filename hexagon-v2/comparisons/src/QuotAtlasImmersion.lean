import QuotAtlasDiagram

/-! The literal open immersion and its maps of section rings. Integrality,
normal stalks, density, and quasi-compactness are conclusions. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K E R Y A : Type} [Field K] [Field E] [Algebra K E]
    [TopologicalSpace Y] [CommRing R] [Algebra K R] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] [CommRing A] [Algebra K A]

def subspaceMap (L : Y → Subalgebra K E) (W : Opens Y) : RingedMap L (fun x : W => L x.val) where
  pt := Subtype.val
  cont := continuous_subtype_val
  app V := {
    toFun s := ⟨fun x => s.val ⟨x.val.val,x.property⟩,by
      intro x
      obtain ⟨B,hb,i,he⟩ := sec_locally s ⟨x.val.val,x.property⟩
      exact ⟨preimage continuous_subtype_val B,hb,preimage_le _ i,fun y hy =>
        he ⟨y.val.val,y.property⟩ hy⟩,
      fun x => sec_mem s ⟨x.val.val,x.property⟩⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    commutes' _ := rfl }
  natural _ _ := rfl
  localOnGerms _ _ _ _ h := h

theorem subspace_sections (L : Y → Subalgebra K E) {W V : Opens Y} (h : V ≤ W) :
    Function.Bijective ((subspaceMap L W).app V) := by
  let o := openId L W
  let Z := preimage (subspaceMap L W).cont V
  let i : Z ≤ ⊤ := le_top
  have h₁ : o.image i ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have h₂ : V ≤ o.image i := fun x hx => ⟨⟨⟨x,h hx⟩,trivial⟩,hx,rfl⟩
  exact ((sameSections L h₁ h₂).trans (o.pull i)).bijective

theorem sections_domain [PreirreducibleSpace Y] (L : Y → Subalgebra K E) {W : Opens Y}
    (h : (W : Set Y).Nonempty) : IsDomain (Sec L W) := by
  have hi : Function.Injective (GivenSheaf.generic L h) := by
    intro s t he
    apply sec_ext
    intro x
    exact (constant_field s x ⟨h.choose,h.choose_spec⟩).trans
      (he.trans (constant_field t ⟨h.choose,h.choose_spec⟩ x))
  exact Function.Injective.isDomain _ hi

theorem normal_stalk [IsDomain R] [IsIntegrallyClosed R] (p : PrimeSpectrum R) :
    IsIntegrallyClosed (Base.rings K R E p) := by
  let := (Sections.coord K E p).toRingHom.toAlgebra
  let : IsLocalization.AtPrime (Base.rings K R E p) p.asIdeal := coord_atPrime p
  exact isIntegrallyClosed_of_isLocalization _ p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors

/-- Explicit geometric properties in the same section model that carries
the B-canonical operator. -/
def OpenGeometry (K : Type) [Field K] [Algebra K R] (U : Set R) : Prop :=
  let W := zariski U
  IsIrreducible (W : Set (PrimeSpectrum R)) ∧ IsCompact (W : Set (PrimeSpectrum R)) ∧
  Dense (W : Set (PrimeSpectrum R)) ∧
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    let L := Base.rings K R E
    let ι := subspaceMap L W
    Topology.IsOpenEmbedding ι.pt ∧ Set.range ι.pt = (W : Set (PrimeSpectrum R)) ∧
    (∀ V : Opens (PrimeSpectrum R), V ≤ W → Function.Bijective (ι.app V)) ∧
    (∀ x : W, IsLocalRing (openRings K E U x) ∧ IsDomain (openRings K E U x) ∧
      IsIntegrallyClosed (openRings K E U x) ∧
      ∃ e : Localization.AtPrime x.val.asIdeal ≃ₐ[K] openRings K E U x,
        ∀ r : R, (e (algebraMap R _ r) : E) = algebraMap R E r) ∧
    (∀ V : Opens W, (V : Set W).Nonempty → IsDomain (Sec (openRings K E U) V)) ∧
    ∀ r : R, ι.app ⊤ (baseOn (Base.regular K R E) le_rfl r) = openCoord K E U r

theorem open_geometry [IsDomain R] [IsIntegrallyClosed R] [IsDomain A]
    {U : Set R} {j : R →ₐ[K] A} (hi : Set.range (comap j.toRingHom) = locus U) :
    OpenGeometry K U := by
  change Set.range (comap j.toRingHom) = (zariski U : Set (PrimeSpectrum R)) at hi
  have hr : IsIrreducible (zariski U : Set (PrimeSpectrum R)) := by
    rw [←hi,←Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (continuous_comap _).continuousOn
  have ht : IsCompact (zariski U : Set (PrimeSpectrum R)) :=
    hi ▸ isCompact_range (continuous_comap j.toRingHom)
  let := isIrreducible_iff_irreducibleSpace.mp hr
  refine ⟨hr,ht,(zariski U).isOpen.dense hr.nonempty,?_⟩
  intro E _ _ _ _ _
  exact ⟨(zariski U).isOpenEmbedding',Subtype.range_val,fun _ h => subspace_sections _ h,
    fun x => ⟨Base.localRings K R E x.val,inferInstance,normal_stalk x.val,local_rings x⟩,
    fun _ h => sections_domain _ h,fun _ => rfl⟩

#print axioms subspace_sections
#print axioms sections_domain
#print axioms normal_stalk
#print axioms open_geometry

end
end QuotAtlas
