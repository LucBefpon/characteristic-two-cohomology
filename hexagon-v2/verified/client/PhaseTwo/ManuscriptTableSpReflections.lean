import PhaseTwo.ManuscriptTableSpCartan
import Extension.FaceData

/-! # §9, the long and short reflections fixing simple roots -/
namespace PhaseTwo.ManuscriptTable
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {a : F.P}

namespace Sp

namespace Based
variable (B : Based d)

open CharTwo.Extension.FaceData

variable (h : d.RootSupport)
include h

theorem reflect_α (x : F.P) :
    B.coord (d.rootReflection B.α x) = ((B.coord x).2,(B.coord x).1) := by
  rw [reflection_apply,B.pair_α h,map_sub,map_smul,B.α_eq]
  apply Prod.ext <;> simp

theorem reflect_β (x : F.P) :
    B.coord (d.rootReflection B.β x) = ((B.coord x).1,-(B.coord x).2) := by
  rw [reflection_apply,B.pair_β h,map_sub,map_smul,B.β_eq]
  apply Prod.ext <;> simp; omega

theorem θ_reflected : d.rootReflection B.α B.β = B.θ := by
  apply B.coord.injective
  rw [B.reflect_α h,B.β_eq,B.θ_eq]

theorem ω₂_reflected : d.rootReflection B.β B.α = B.ω₂ := by
  apply B.coord.injective
  rw [B.reflect_β h,B.α_eq,B.ω₂_eq]
  decide

variable [Infinite K]

theorem pair_θ (x : F.P) : Lattice.pair x (d.coroot B.θ) = (B.coord x).1 := by
  have ht := pair_coroot_reflection B.α_mem B.β_mem (by rw [B.θ_reflected h]; exact B.θ_mem) x
  rw [B.θ_reflected h,B.αβ h,B.pair_β h,B.pair_α h] at ht
  omega

theorem pair_ω₂ (x : F.P) :
    Lattice.pair x (d.coroot B.ω₂) = (B.coord x).1 + (B.coord x).2 := by
  have ht := pair_coroot_reflection B.β_mem B.α_mem (by rw [B.ω₂_reflected h]; exact B.ω₂_mem) x
  rw [B.ω₂_reflected h,B.βα h,B.pair_β h,B.pair_α h] at ht
  omega

/-- Reflection in the long root 2e₁. -/
def long : F.P ≃ₗ[ℤ] F.P := rootReflectionEquiv d B.θ_mem

/-- Reflection in the short root e₁+e₂. -/
def short : F.P ≃ₗ[ℤ] F.P := rootReflectionEquiv d B.ω₂_mem

theorem long_coordinates (x : F.P) :
    B.coord (B.long x) = (-(B.coord x).1,(B.coord x).2) := by
  change B.coord (d.rootReflection B.θ x) = _
  rw [reflection_apply,B.pair_θ h,map_sub,map_smul,B.θ_eq]
  apply Prod.ext <;> simp; omega

theorem short_coordinates (x : F.P) :
    B.coord (B.short x) = (-(B.coord x).2,-(B.coord x).1) := by
  change B.coord (d.rootReflection B.ω₂ x) = _
  rw [reflection_apply,B.pair_ω₂ h,map_sub,map_smul,B.ω₂_eq]
  apply Prod.ext <;> simp

theorem long_action (x : F.P) : B.long x = -d.rootReflection B.β x := by
  apply B.coord.injective
  rw [B.long_coordinates h,map_neg,B.reflect_β h]
  simp

theorem short_action (x : F.P) : B.short x = -d.rootReflection B.α x := by
  apply B.coord.injective
  rw [B.short_coordinates h,map_neg,B.reflect_α h]
  rfl

theorem lengths :
    0 < d.metric B.ω₂ B.ω₂ ∧ d.metric B.θ B.θ = 2 * d.metric B.ω₂ B.ω₂ := by
  have ht := d.metric_pair B.β_mem B.α
  have hu := d.metric_pair B.α_mem B.β
  rw [B.αβ h,d.metric_symm B.α B.β] at ht
  rw [B.βα h] at hu
  refine ⟨d.metric_pos ((d.positive _).mp B.ω₂_mem).1,?_⟩
  rw [← B.θ_reflected h,← B.ω₂_reflected h,d.metric_invariant B.α_mem,d.metric_invariant B.β_mem]
  omega

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
