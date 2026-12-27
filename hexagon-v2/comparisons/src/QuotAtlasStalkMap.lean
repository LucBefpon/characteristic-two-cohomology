import QuotAtlasOnOpen
import Char2AtlasResidue
import Char2AtlasMapEquivalence

/-! A point of the open and a local test of its coordinates give the
unique homomorphism on the actual localized stalk. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K R E S : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing S] [Algebra K S] {U : Set R}

def openCoord (K E : Type) [Field K] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] (U : Set R) :
    R →ₐ[K] Sec (openRings K E U) ⊤ :=
  (onQuotient E U).toAlgHom.comp (restrictGlobal K U)

theorem coord_stalk (x : zariski U) (r : R) :
    germ (openRings K E U) (U := ⊤) ⟨x,trivial⟩ (openCoord K E U r) =
      Sections.coord K E x.val r := rfl

theorem coord_unit_iff (p : PrimeSpectrum R) (r : R) :
    IsUnit (Sections.coord K E p r) ↔ r ∉ p.asIdeal := Base.unit_at rfl rfl

theorem coord_atPrime (p : PrimeSpectrum R) :
    letI := (Sections.coord K E p).toRingHom.toAlgebra
    IsLocalization.AtPrime (Base.rings K R E p) p.asIdeal := by
  let := (Sections.coord K E p).toRingHom.toAlgebra
  apply (isLocalization_iff p.asIdeal.primeCompl (Base.rings K R E p)).mpr
  refine ⟨fun b => Sections.coord_unit b.property,fun z => ?_,fun {u v} he => ?_⟩
  · obtain ⟨b,a,hb,h⟩ := (Base.mem_iff K p _).mp z.property
    exact ⟨⟨a,b,hb⟩,Subtype.ext h⟩
  · have e : u = v := IsFractionRing.injective R E (congrArg Subtype.val he)
    exact ⟨1,by rw [e]⟩

theorem coord_lift (p : PrimeSpectrum R) (v : R →ₐ[K] S)
    (hv : ∀ r, IsUnit (v r) ↔ r ∉ p.asIdeal) :
    ∃! u : Base.rings K R E p →ₐ[K] S, IsLocalHom u ∧
      ∀ r, u (Sections.coord K E p r) = v r := by
  let B := Base.rings K R E p
  let := (Sections.coord K E p).toRingHom.toAlgebra
  let : IsScalarTower K R B :=
    IsScalarTower.of_algebraMap_eq fun k => ((Sections.coord K E p).commutes k).symm
  let : IsLocalization.AtPrime B p.asIdeal := coord_atPrime p
  have hu (b : p.asIdeal.primeCompl) : IsUnit (v b) := (hv _).mpr b.property
  let u : B →ₐ[K] S := IsLocalization.liftAlgHom hu
  have he (r : R) : u (Sections.coord K E p r) = v r := IsLocalization.lift_eq _ _
  refine ⟨u,⟨⟨fun t ht => ?_⟩,he⟩,fun u' h' => ?_⟩
  · obtain ⟨b,a,hb,h⟩ := (Base.mem_iff K p _).mp t.property
    have eq : t * Sections.coord K E p b = Sections.coord K E p a := Subtype.ext h
    have ha : IsUnit (v a) := by
      rw [←he,←eq,map_mul,he]
      exact ht.mul ((hv b).mpr hb)
    exact isUnit_of_mul_isUnit_left (eq.symm ▸ Sections.coord_unit ((hv a).mp ha))
  · have eq : u'.toRingHom = u.toRingHom := by
      apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
      apply RingHom.ext
      intro r
      exact (h'.2 r).trans (he r).symm
    exact AlgHom.ext fun r => DFunLike.congr_fun eq r

theorem open_reps (K E : Type) [Field K] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] (U : Set R) :
    Representatives (openRings K E U) := by
  let c := fun _ : Unit => Base.chart K R E
  exact open_representatives (representatives c (fun p => ⟨(),Base.cover K R E p⟩)) _

#print axioms coord_lift
#print axioms open_reps

end
end QuotAtlas
