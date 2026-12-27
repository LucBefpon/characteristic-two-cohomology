import PhaseTwo.ManuscriptVolumeFrame

/-!
# Extending relatively linear maps by clearing denominators in the base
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
    [IsDomain B] [IsDomain R] [Algebra R E] [IsFractionRing R E]
    [Algebra B K] [IsFractionRing B K] [Algebra B E] [IsScalarTower B R E]
    [IsScalarTower B K E]

def Squares (B R : Type) [CommRing B] [CommRing R] [Algebra B R] : Prop :=
  ∀ z : R, z ^ 2 ∈ Set.range (algebraMap B R)

omit [IsDomain B] in
theorem Squares.present (hs : Squares B R) (z : E) :
    ∃ (a : R) (b : B), b ≠ 0 ∧ algebraMap B E b * z = algebraMap R E a := by
  obtain ⟨a,r,hr,ha⟩ := Jacobson.clear_square R z
  obtain ⟨b,hb⟩ := hs r
  have hn : b ≠ 0 := fun he => pow_ne_zero 2 hr (hb.symm.trans (by rw [he,map_zero]))
  exact ⟨a,b,hn,by rw [IsScalarTower.algebraMap_apply B R E,hb,mul_comm,ha]⟩

omit [IsDomain R] [IsFractionRing R E] in
theorem extend_linear (δ : E →+ E)
    (hs : ∀ b : B, ∀ z, δ (algebraMap B E b * z) = algebraMap B E b * δ z) :
    ∃ u : E →ₗ[K] E, ∀ z, u z = δ z := by
  suffices ∀ c : K, ∀ z, δ (c • z) = c • δ z from
    ⟨{ δ with map_smul' := this },fun _ => rfl⟩
  intro c z
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective B c
  have hn := nonZeroDivisors.ne_zero hb
  have he : algebraMap B K b * c = algebraMap B K a :=
    (mul_comm ..).trans ((div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hn)).mp h).symm
  have h₁ : algebraMap B E b ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply B K E]
    exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hn)
  have h₂ (w : E) : algebraMap B E b * (c • w) = algebraMap B E a * w := by
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply B K E,
      IsScalarTower.algebraMap_apply B K E,← mul_assoc,←map_mul,he]
  apply mul_left_cancel₀ h₁
  rw [←hs,h₂,h₂,hs]

end
end PhaseTwo.ManuscriptVolume
