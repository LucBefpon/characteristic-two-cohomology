import QuotAtlasRead
import Char2AtlasSheafModel
import Char2AtlasBaseLocalization
import Char2AtlasOpenOperator

/-! Compatibility on all subopens and a concrete quasi-affine patch. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K R E S : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing S] [Algebra K S] {U V : Set R}

namespace Sections

def smaller (h : zariski V ≤ zariski U) (p : Test K V S) : Test K U S :=
  ⟨p.val,(covers_iff _ _).mpr fun q => h ((covers_iff _ _).mp p.property q)⟩

def restriction (K : Type) [Field K] [Algebra K R] (h : zariski V ≤ zariski U) :
    global (represented K U) →ₐ[K] global (represented K V) where
  toFun f := ⟨fun _ p => atPoint (P := represented K U) f.val (smaller h p),
    fun u p => f.property u (smaller h p)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem comparison_natural (h : zariski V ≤ zariski U) (f : global (represented K U)) :
    comparison E V (restriction K h f) = restrict h (comparison E U f) := rfl

theorem comparison_coord (r : R) :
    comparison E U (restrictGlobal K U r) =
      baseOn (Base.regular K R E) (show zariski U ≤ ⊤ from le_top) r := rfl

theorem comparison_value (s : Sections K E U) (p : Test K U S) (a b : R)
    (h : Fraction s b a) :
    atPoint (P := represented K U) ((comparison E U).symm s).val p * p.val b = p.val a := by
  have he : (comparison E U).symm s = asFunction s :=
    (comparison E U).symm_apply_eq.mpr (read_asFunction s).symm
  rw [he]
  exact value_spec s p b a h

/-- The principal localization assertion uses the restriction of coordinates. -/
theorem comparison_basic (b : R) :
    let j := (comparison E ({b} : Set R)).toAlgHom.comp (restrictGlobal K {b})
    letI := j.toRingHom.toAlgebra
    IsLocalization.Away b (Sections K E {b}) := by
  intro j
  apply Base.away K E b
  intro p
  rw [mem_zariski]
  simp only [Set.mem_singleton_iff,exists_eq_left,mem_basicOpen]

end Sections

/-- The open is represented by its literal inclusion, with the restriction
of the section sheaf of Spec R. -/
def inclusion (K E : Type) [Field K] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] (U : Set R) :
    Identification (Base.rings K R E) (Base.rings K R E) (zariski U) :=
  ⟨Subtype.val,(zariski U).isOpenEmbedding',fun _ => rfl⟩

def patch (K E : Type) [Field K] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain R] (U : Set R) :
    (GivenSheaf.concrete (Base.rings K R E)).Patch R (zariski U) :=
  GivenSheaf.of_identification (inclusion K E U)

theorem patch_coord [IsDomain R] (r : R) :
    (patch K E U).coord r = Sections.comparison E U (restrictGlobal K U r) := rfl

theorem patch_range [IsDomain R] :
    Set.range (patch K E U).pt = locus U := Subtype.range_val

/-- Covering tests are exactly the maps of affine spectra into this open. -/
theorem test_iff (p : R →ₐ[K] S) :
    Covers p U ↔ Set.range (comap p.toRingHom) ⊆ (zariski U : Set (PrimeSpectrum R)) :=
  (covers_iff p U).trans Set.range_subset_iff.symm

/-- At each prime the assigned ring is the localization of the original algebra. -/
theorem local_rings (x : zariski U) :
    ∃ e : Localization.AtPrime x.val.asIdeal ≃ₐ[K] Base.rings K R E x.val,
      ∀ r : R, (e (algebraMap R _ r) : E) = algebraMap R E r := by
  let i := IsLocalization.lift (S := Localization.AtPrime x.val.asIdeal)
    (g := algebraMap R E) (fun b : x.val.asIdeal.primeCompl =>
      isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp
        (show b.val ≠ 0 from fun h => b.property (h.symm ▸ x.val.asIdeal.zero_mem))))
  have hi (r : R) : i (algebraMap R _ r) = algebraMap R E r := IsLocalization.lift_eq _ _
  obtain ⟨e,he⟩ := Base.localization K x.val (RingHom.id E) i hi
  exact ⟨e,fun r => (he _).trans (hi r)⟩

#print axioms Sections.comparison_natural
#print axioms Sections.comparison_basic
#print axioms patch_coord
#print axioms local_rings

end
end QuotAtlas
