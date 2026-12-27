import PhaseTwo.ManuscriptTableSpAxes
import PhaseTwo.ManuscriptTableSpReflections

/-! # §9, bringing each symplectic reflection to the printed chamber -/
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

/-- Conjugacy by a product of root reflections on the character
lattice. The conjugating map thus has a normalizer representative. -/
def WeylConjugate (d : F.Data) (w u : F.P ≃ₗ[ℤ] F.P) : Prop :=
  ∃ v : F.P ≃ₗ[ℤ] F.P, v.toLinearMap ∈ d.reflections ∧ ∀ x, v (w x) = u (v x)

theorem WeylConjugate.refl (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : WeylConjugate d w w :=
  ⟨LinearEquiv.refl ℤ F.P,d.reflections.one_mem,fun _ => rfl⟩

theorem WeylConjugate.implemented {u : F.P ≃ₗ[ℤ] F.P} (h : WeylConjugate d w u) :
    ∃ (n : G.Point K) (v : F.P ≃ₗ[ℤ] F.P), F.Implements n v.toLinearMap ∧
      ∀ x, v (w x) = u (v x) := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨n,hn⟩ := d.reflections_normalize hv
  exact ⟨n,v,hn,he⟩

namespace Based
variable (B : Based d) [Infinite K] (h : d.RootSupport)
include h

omit [Infinite K] in
theorem exchange_α :
    d.rootReflection B.α B.θ = B.β ∧ d.rootReflection B.α B.β = B.θ :=
  ⟨B.coord.injective (by rw [B.reflect_α h,B.θ_eq,B.β_eq]),B.θ_reflected h⟩

omit [Infinite K] in
theorem exchange_β :
    d.rootReflection B.β B.θ = B.θ ∧ d.rootReflection B.β B.β = -B.β :=
  ⟨B.coord.injective (by rw [B.reflect_β h,B.θ_eq]; decide),d.reflection_neg _ B.β_mem⟩

theorem long_axes : B.long B.θ = -B.θ ∧ B.long B.β = B.β :=
  ⟨d.reflection_neg _ B.θ_mem,by rw [B.long_action h,(B.exchange_β h).2,neg_neg]⟩

theorem short_axes : B.short B.θ = -B.β ∧ B.short B.β = -B.θ :=
  ⟨by rw [B.short_action h,(B.exchange_α h).1],by rw [B.short_action h,(B.exchange_α h).2]⟩

theorem conjugate_long (hθ : w B.θ = B.θ) (hβ : w B.β = -B.β) : WeylConjugate d w B.long := by
  refine ⟨rootReflectionEquiv d B.α_mem,d.reflection_mem _ B.α_mem,?_⟩
  apply B.hom_ext (u := (d.rootReflection B.α).comp w.toLinearMap)
    (v := B.long.toLinearMap.comp (d.rootReflection B.α))
  · change d.rootReflection B.α (w B.θ) = B.long (d.rootReflection B.α B.θ)
    rw [hθ,(B.exchange_α h).1,(B.long_axes h).2]
  change d.rootReflection B.α (w B.β) = B.long (d.rootReflection B.α B.β)
  rw [hβ,map_neg,(B.exchange_α h).2,(B.long_axes h).1]

theorem conjugate_short (hθ : w B.θ = B.β) (hβ : w B.β = B.θ) : WeylConjugate d w B.short := by
  refine ⟨rootReflectionEquiv d B.β_mem,d.reflection_mem _ B.β_mem,?_⟩
  apply B.hom_ext (u := (d.rootReflection B.β).comp w.toLinearMap)
    (v := B.short.toLinearMap.comp (d.rootReflection B.β))
  · change d.rootReflection B.β (w B.θ) = B.short (d.rootReflection B.β B.θ)
    rw [hθ,(B.exchange_β h).1,(B.exchange_β h).2,(B.short_axes h).1]
  change d.rootReflection B.β (w B.β) = B.short (d.rootReflection B.β B.β)
  rw [hβ,(B.exchange_β h).1,(B.exchange_β h).2,map_neg,(B.short_axes h).2,neg_neg]

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
