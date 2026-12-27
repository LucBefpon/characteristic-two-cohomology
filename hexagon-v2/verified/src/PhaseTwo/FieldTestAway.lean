import PhaseTwo.FieldTestMap
import ExtensionA204.IntegrationDischarge

/-! # The localization on a principal open commutes with field extension -/
namespace PhaseTwo.FieldTest
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open CharTwo.ExtensionA204.IntegrationDischarge
open Algebra.TensorProduct
variable {K L B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {R : Type} [CommRing R] [Algebra L R]

def away (j : B →+* C) (s : B) : Localization.Away s →+* Localization.Away (j s) :=
  IsLocalization.Away.lift s
    (g := (algebraMap C (Localization.Away (j s))).comp j)
    (IsLocalization.Away.algebraMap_isUnit (j s))

theorem away_apply (s b : B) : away j s (algebraMap B _ b) = algebraMap C _ (j b) :=
  IsLocalization.Away.lift_eq s (g := (algebraMap C (Localization.Away (j s))).comp j)
    (IsLocalization.Away.algebraMap_isUnit (j s)) b

include h in
theorem away_extends (s : B) : Scalar.Extends K L (away j s) := by
  let := Algebra.compHom (Localization.Away (j s)) (algebraMap K L)
  let t := IsScalarTower.of_compHom K L (Localization.Away (j s))
  let ι := IsScalarTower.toAlgHom K B (Localization.Away s)
  let ι' := IsScalarTower.toAlgHom L C (Localization.Away (j s))
  let u := awayLiftAlgHom (h.point ι')
    (s := s) (show IsUnit (h.point ι' s) from IsLocalization.Away.algebraMap_isUnit (j s))
  have hu (x : Localization.Away s) : u x = away j s x := rfl
  let a := Scalar.extend L u
  have ha (x : Localization.Away s) : a ((1 : L) ⊗ₜ[K] x) = away j s x :=
    (Scalar.extend_one L u x).trans (hu x)
  let i := includeRight (R := K) (A := L) (B := Localization.Away s)
  let p := lift h (i.comp ι)
  have hp (b : B) : p (j b) = i (algebraMap B _ b) := lift_apply h (i.comp ι) b
  have hs : IsUnit (p (j s)) := by
    rw [hp]
    exact (IsLocalization.Away.algebraMap_isUnit s).map i
  let v := awayLiftAlgHom p hs
  have hv (c : C) : v (algebraMap C _ c) = p c := awayLiftAlgHom_algebraMap p hs c
  have hav : a.comp v = AlgHom.id L _ := by
    have e : a.comp p = ι' := by
      apply FieldTest.ext h
      intro b
      rw [AlgHom.comp_apply,hp]
      exact (ha _).trans (away_apply s b)
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (j s))
    ext c
    change a (v (algebraMap C _ c)) = algebraMap C _ c
    rw [hv]
    exact DFunLike.congr_fun e c
  have hva : v.comp a = AlgHom.id L _ := by
    have e : v.toRingHom.comp (away j s) = i.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      ext b
      change v (away j s (algebraMap B _ b)) = i (algebraMap B _ b)
      rw [away_apply,hv,hp]
    apply Scalar.ext L
    intro x
    rw [AlgHom.comp_apply,ha]
    exact DFunLike.congr_fun e x
  exact ⟨AlgEquiv.ofAlgHom a v hav hva,ha⟩

end
end PhaseTwo.FieldTest
