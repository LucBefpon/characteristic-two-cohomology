import Char2AtlasBaseProduct

/-! Explicit identification of the affine model's stalk with the
mathlib prime localization of the original algebra, over K and R. -/
namespace Char2Atlas.Base
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable (K : Type) [Field K] {R Q H : Type} [CommRing R] [Algebra K R]
    [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    [CommRing H]

theorem localization (p : PrimeSpectrum R) (j : Q →+* H)
    (k : Localization.AtPrime p.asIdeal →+* H)
    (h : ∀ r, k (algebraMap R _ r) = j (algebraMap R Q r)) :
    ∃ e : Localization.AtPrime p.asIdeal ≃ₐ[K] rings K R Q p,
      ∀ a, j (e a) = k a := by
  let B := rings K R Q p
  let i : R →ₐ[K] B := (IsScalarTower.toAlgHom K R Q).codRestrict B
    (fun a => regular K R Q a _ (Set.mem_univ p))
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  have : IsLocalization.AtPrime B p.asIdeal := by
    apply (isLocalization_iff p.asIdeal.primeCompl B).mpr
    refine ⟨fun b => ?_, fun z => ?_, fun {a b} he => ?_⟩
    · have hb : (b : R) ≠ 0 := fun hb => b.property (hb.symm ▸ p.asIdeal.zero_mem)
      have hn : algebraMap R Q b ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hb
      have hi : (algebraMap R Q b)⁻¹ ∈ B :=
        (mem_iff K p _).mpr ⟨b, 1, b.property, (inv_mul_cancel₀ hn).trans (map_one _).symm⟩
      exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : B) (Subtype.ext (mul_inv_cancel₀ hn))
    · obtain ⟨b, a, hb, he⟩ := (mem_iff K p _).mp z.property
      exact ⟨⟨a, b, hb⟩, Subtype.ext he⟩
    · have e : a = b := IsFractionRing.injective R Q (congrArg Subtype.val he)
      exact ⟨1, by rw [e]⟩
  let e := IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal) B
  have he : (j.comp B.val.toRingHom).comp e.toRingEquiv.toRingHom = k := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    apply RingHom.ext
    intro r
    change j (e (algebraMap R _ r)) = k (algebraMap R _ r)
    rw [e.commutes]
    exact (h r).symm
  exact ⟨e.restrictScalars K, fun a => DFunLike.congr_fun he a⟩

end
end Char2Atlas.Base
