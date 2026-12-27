import QuotAtlasGerms

/-! Derive the target function field and the open identification.
All the generic coordinates come from the upper quotient. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas
noncomputable section
set_option autoImplicit false

variable {K R E Y ι : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    [TopologicalSpace Y] {O : Opens Y} {U : Set R} {P : GivenSheaf K E Y}
    {w : O ≃ₜ zariski U} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T)

theorem target_nonempty (w : O ≃ₜ zariski U) (hu : (zariski U : Set (PrimeSpectrum R)).Nonempty) :
    (O : Set Y).Nonempty := by
  obtain ⟨p,hp⟩ := hu
  exact ⟨_,(w.symm ⟨p,hp⟩).property⟩

include a in
/-- Find a point with full function field by passing to the generic point
of a target chart meeting the given open. -/
theorem field_point (ho : (O : Set Y).Nonempty) :
    ∃ x : O, ∀ z : E, z ∈ P.stalks x.val := by
  obtain ⟨y,hy⟩ := ho
  obtain ⟨i,p,rfl⟩ := a.cover y
  refine ⟨⟨_,(a.charts i).generic_mem p hy⟩,fun z => ?_⟩
  obtain ⟨u,v,hv,h⟩ := IsFractionRing.div_surjective (T i) z
  have hv' : (v : E) ≠ 0 :=
    (IsLocalization.map_units E (⟨v,hv⟩ : nonZeroDivisors (T i))).ne_zero
  refine ((a.charts i).localRing ⊥ _).mpr ⟨v,u,mem_nonZeroDivisors_iff_ne_zero.mp hv,?_⟩
  rw [←h]
  exact div_mul_cancel₀ _ hv'

namespace PieceMaps
variable (c : PieceMaps P w) (hu : (zariski U : Set (PrimeSpectrum R)).Nonempty)

theorem tower :
    letI := (c.scalar hu).toRingHom.toAlgebra
    IsScalarTower K R E :=
  letI := (c.scalar hu).toRingHom.toAlgebra
  IsScalarTower.of_algebraMap_eq fun k => ((c.scalar hu).commutes k).symm

variable [PreirreducibleSpace Y] [IsDomain R]

include a in
theorem fraction :
    letI := (c.scalar hu).toRingHom.toAlgebra
    IsFractionRing R E := by
  let := (c.scalar hu).toRingHom.toAlgebra
  have hi : Function.Injective (algebraMap R E) := c.scalar_injective hu a
  let := (faithfulSMul_iff_algebraMap_injective R E).mpr hi
  obtain ⟨x,hx⟩ := field_point a (target_nonempty w hu)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨b,t,hb,he⟩ := c.germ_fraction hu x z (hx z)
  have hn : b ≠ 0 := fun h => hb (h.symm ▸ (primeAt w x).asIdeal.zero_mem)
  exact ⟨t,b,(eq_div_iff ((map_ne_zero_iff _ hi).mpr hn)).mpr he⟩

def identify (a : P.Cover T) :
    letI := (c.scalar hu).toRingHom.toAlgebra
    letI := c.tower hu
    letI := c.fraction a hu
    Identification P.stalks (Base.rings K R E) O := by
  let := (c.scalar hu).toRingHom.toAlgebra
  let := c.tower hu
  let := c.fraction a hu
  refine ⟨primeAt w,primeAt_open w,fun x => ?_⟩
  ext z
  exact (c.stalk_formula hu x z).trans (Base.mem_iff K (primeAt w x) z).symm

#print axioms field_point
#print axioms fraction
#print axioms identify

end PieceMaps
end
end QuotAtlas
