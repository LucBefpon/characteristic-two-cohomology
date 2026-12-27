import PhaseTwo.ManuscriptVolumeRepresent
import PhaseTwo.ManuscriptVolumeExtend

/-!
# Descent of integral values to a normal base ring
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [IsDomain R] [Algebra R E] [IsFractionRing R E]
    [Algebra B K] [IsFractionRing B K] [Algebra B E] [IsScalarTower B R E]
    [IsScalarTower B K E]

include K in
theorem base_inj : Function.Injective (algebraMap B E) := by
  rw [IsScalarTower.algebraMap_eq B K E]
  exact (algebraMap K E).injective.comp (IsFractionRing.injective B K)

omit [IsFractionRing B K] in
theorem base_scale (g : E →ₗ[K] E) (b : B) (z : E) :
    g (algebraMap B E b * z) = algebraMap B E b * g z := by
  rw [IsScalarTower.algebraMap_apply B K E,←Algebra.smul_def,map_smul,Algebra.smul_def]

omit [IsDomain R] [IsFractionRing R E] in
theorem values [IsIntegrallyClosed B] (hs : Squares B R) {z : E}
    (h : z ∈ Set.range (algebraMap K E)) (h' : z ∈ Set.range (algebraMap R E)) :
    z ∈ Set.range (algebraMap B E) := by
  obtain ⟨c,rfl⟩ := h
  obtain ⟨a,ha⟩ := h'
  obtain ⟨b,hb⟩ := hs a
  have he : c^2 = algebraMap B K b := by
    apply (algebraMap K E).injective
    rw [map_pow,←ha,←map_pow,←hb,← IsScalarTower.algebraMap_apply B K E,
      ← IsScalarTower.algebraMap_apply B R E]
  have hi : IsIntegral B c := IsIntegral.of_pow (n := 2) (by decide) (by
    rw [he];exact isIntegral_algebraMap)
  obtain ⟨u,hu⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed B) hi
  exact ⟨u,by rw [←hu,←IsScalarTower.algebraMap_apply B K E]⟩

omit [IsDomain R] [IsFractionRing R E] in
theorem restrict_linear (g : E →ₗ[K] E)
    (h : ∀ a : R, g (algebraMap R E a) ∈ Set.range (algebraMap B E)) :
    ∃ t : R →ₗ[B] B, ∀ a, algebraMap B E (t a) = g (algebraMap R E a) := by
  choose t ht using h
  have hi := base_inj (K := K) (B := B) (E := E)
  refine ⟨{ toFun := t, map_add' := ?_, map_smul' := ?_ },ht⟩
  · intro a b
    apply hi
    rw [map_add,ht,ht,ht,map_add,map_add]
  intro b a
  apply hi
  change algebraMap B E (t (b • a)) = algebraMap B E (b*t a)
  rw [map_mul,ht,ht,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply B R E,base_scale]

end
end PhaseTwo.ManuscriptVolume
