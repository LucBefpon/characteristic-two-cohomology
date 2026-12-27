import QuotAtlasImmersion
import Mathlib.RingTheory.Localization.AsSubring

/-! Genuine affine charts of the quotient inside a single function field.
The stalk comparison is at arbitrary primes, by clearing two denominators. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R E : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {U : Set R} {b : R} {T : Subalgebra K E} [Algebra R T] [IsScalarTower R T E]

theorem germ_away (b : R) [IsLocalization.Away b T] (p : PrimeSpectrum T) (z : E) :
    z ∈ Base.rings K R E (comap (algebraMap R T) p) ↔ Germ p.asIdeal z := by
  rw [Base.mem_iff]
  have val (r : R) : (algebraMap R T r : E) = algebraMap R E r :=
    (IsScalarTower.algebraMap_apply R T E r).symm
  constructor
  · rintro ⟨s,a,hs,ha⟩
    exact ⟨algebraMap R T s,algebraMap R T a,hs,by rw [val,val,ha]⟩
  rintro ⟨s,a,hs,ha⟩
  obtain ⟨⟨r,u⟩,hr⟩ := IsLocalization.surj (Submonoid.powers b) s
  obtain ⟨⟨t,v⟩,ht⟩ := IsLocalization.surj (Submonoid.powers b) a
  change s * algebraMap R T u.val = algebraMap R T r at hr
  change a * algebraMap R T v.val = algebraMap R T t at ht
  refine ⟨r*v.val,t*u.val,?_,?_⟩
  · change algebraMap R T (r*v.val) ∉ p.asIdeal
    rw [map_mul,←hr]
    exact p.isPrime.mul_notMem (p.isPrime.mul_notMem hs
      (Ideal.notMem_of_isUnit _ (IsLocalization.map_units T u)))
      (Ideal.notMem_of_isUnit _ (IsLocalization.map_units T v))
  have h₁ : (s : E) * algebraMap R E u.val = algebraMap R E r := by
    simpa only [Subalgebra.coe_mul,val] using congrArg Subtype.val hr
  have h₂ : (a : E) * algebraMap R E v.val = algebraMap R E t := by
    simpa only [Subalgebra.coe_mul,val] using congrArg Subtype.val ht
  rw [map_mul,map_mul,←h₁,←h₂,←mul_assoc,←mul_assoc,ha,mul_right_comm]

def affineChart (U : Set R) (b : R) (hb : b ∈ U) (T : Subalgebra K E)
    [Algebra R T] [IsScalarTower R T E] [IsLocalization.Away b T] :
    Affine (openRings K E U) T where
  pt p := ⟨comap (algebraMap R T) p,(mem_zariski _).mpr ⟨b,hb,
    (localization_away_comap_range T b).subset ⟨p,rfl⟩⟩⟩
  emb := Topology.IsOpenEmbedding.of_comp _ (zariski U).isOpenEmbedding'
    (localization_away_isOpenEmbedding T b)
  localRing := germ_away b

theorem affineChart_mem (hb : b ∈ U) (T : Subalgebra K E) [Algebra R T] [IsScalarTower R T E]
    [IsLocalization.Away b T] (x : zariski U) :
    x ∈ (affineChart U b hb T).domain ↔ x.val ∈ basicOpen b := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (localization_away_comap_range T b).subset ⟨p,rfl⟩
  intro h
  obtain ⟨p,hp⟩ := (localization_away_comap_range T b).symm.subset h
  exact ⟨p,Subtype.ext hp⟩

#print axioms germ_away
#print axioms affineChart
#print axioms affineChart_mem

end
end QuotAtlas
