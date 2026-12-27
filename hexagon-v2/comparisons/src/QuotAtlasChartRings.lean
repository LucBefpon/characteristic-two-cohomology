import QuotAtlasChart
import CharTwo.LocalParameterSpace

/-! Each nonempty principal open carries a normal finite type domain
inside the chosen fraction field, with the original localization map. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K R E : Type} [Field K] [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] {U : Set R}

theorem finite_basic (h : IsCompact (zariski U : Set (PrimeSpectrum R))) :
    ∃ L : Finset {b : R // b ∈ U ∧ b ≠ 0},
      ∀ x : zariski U, ∃ i : L, x.val ∈ basicOpen i.val.val := by
  let D (b : {b : R // b ∈ U ∧ b ≠ 0}) := (basicOpen b.val : Set (PrimeSpectrum R))
  have cover : (zariski U : Set (PrimeSpectrum R)) ⊆ ⋃ b, D b := by
    intro x hx
    obtain ⟨b,hb,hn⟩ := (mem_zariski x).mp hx
    exact Set.mem_iUnion.mpr ⟨⟨b,hb,fun he => hn (he.symm ▸ x.asIdeal.zero_mem)⟩,hn⟩
  obtain ⟨L,hl⟩ := h.elim_finite_subcover D (fun b => (basicOpen b.val).isOpen) cover
  refine ⟨L,fun x => ?_⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hl x.property)
  obtain ⟨hit,hx⟩ := Set.mem_iUnion.mp hi
  exact ⟨⟨i,hit⟩,hx⟩

variable [IsDomain R] [IsIntegrallyClosed R] [Algebra.FiniteType K R]

theorem chart_ring (K E : Type) [Field K] [Algebra K R] [Algebra.FiniteType K R]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {b : R} (hb : b ≠ 0) :
    ∃ (T : Subalgebra K E) (_ : Algebra R T) (_ : IsScalarTower R T E)
      (_ : IsScalarTower K R T) (_ : IsLocalization.Away b T),
      IsFractionRing T E ∧ IsIntegrallyClosed T ∧ Algebra.FiniteType K T := by
  let hn := powers_le_nonZeroDivisors_of_noZeroDivisors hb
  let S := Localization.subalgebra E (Submonoid.powers b) hn
  let T := S.restrictScalars K
  let : Algebra R T := (inferInstance : Algebra R S)
  let : IsScalarTower R T E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq fun k =>
    Subtype.ext (IsScalarTower.algebraMap_apply K R E k)
  let : IsLocalization.Away b T := (inferInstance : IsLocalization (Submonoid.powers b) S)
  exact ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers b) T E hn,
    isIntegrallyClosed_of_isLocalization T (Submonoid.powers b) hn,
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K R) (CharTwo.Local.away_finite b)⟩

#print axioms finite_basic
#print axioms chart_ring

end
end QuotAtlas
