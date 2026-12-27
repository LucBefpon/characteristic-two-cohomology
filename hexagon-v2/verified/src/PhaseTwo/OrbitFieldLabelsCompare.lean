import PhaseTwo.OrbitFieldLabelsSeparable

/-! Lifting field automorphisms compares orbits and the separable stabilizer fields. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E L X Y : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L] [LE X] [LE Y]

namespace LabelAction
variable (s : LabelAction K E X) (t : LabelAction K L Y)
    (u : X ↪o Y)
    (hu : ∀ {σ : L ≃ₐ[K] L} {τ : E ≃ₐ[K] E},
      (∀ b, σ (algebraMap E L b) = algebraMap E L (τ b)) →
      ∀ i, t.move σ (u i) = u (s.move τ i))

include hu

theorem fixes_image (i : X) (γ : L ≃ₐ[E] L) : t.move (γ.restrictScalars K) (u i) = u i := by
  rw [hu (τ := 1) (fun b => γ.commutes b),s.move_one]

theorem fixes_restrict [Normal K E] (i : X) (σ : L ≃ₐ[K] L) :
    t.move σ (u i) = u i ↔ s.move (σ.restrictNormal E) i = i := by
  rw [hu (τ := σ.restrictNormal E) (fun b => (σ.restrictNormal_commutes E b).symm),
    u.injective.eq_iff]

variable [IsAlgClosed L]

theorem fixed_image_iff [Normal K E] (i : X) : u i ∈ t.fixed ↔ i ∈ s.fixed := by
  constructor
  · intro hv τ
    obtain ⟨σ,h⟩ := AutoLift.exists_lift L τ
    exact u.injective ((hu h i).symm.trans (hv σ))
  intro hv σ
  exact (hu (τ := σ.restrictNormal E) (fun b => (σ.restrictNormal_commutes E b).symm) i).trans
    (congrArg u (hv _))

theorem orbit_bijOn [Normal K E] (i : X) : Set.BijOn u (s.orbit i) (t.orbit (u i)) := by
  refine ⟨?_,u.injective.injOn,?_⟩
  · rintro _ ⟨τ,rfl⟩
    obtain ⟨σ,h⟩ := AutoLift.exists_lift L τ
    exact ⟨σ,hu h i⟩
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,⟨σ.restrictNormal E,rfl⟩,
    (hu (τ := σ.restrictNormal E) (σ := σ) (fun b => (σ.restrictNormal_commutes E b).symm) i).symm⟩

variable [IsGalois K E]

theorem image_field (i : X) :
    (s.field i).map (IsScalarTower.toAlgHom K E L) = t.separable (u i) := by
  ext x
  rw [mem_map,t.mem_separable]
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨IsSeparable.map _ (RingHom.injective _) (IsGalois.separable K y),fun σ h => ?_⟩
    rw [IsScalarTower.toAlgHom_apply,← σ.restrictNormal_commutes E]
    exact congrArg (algebraMap E L) ((s.mem_field i y).mp hy _
      ((fixes_restrict s t u hu i σ).mp h))
  rintro ⟨hx,hg⟩
  obtain ⟨y,rfl⟩ := separable_fixed (IsSeparable.tower_top E hx)
    (fun γ => hg _ (fixes_image s t u hu i γ))
  refine ⟨y,(s.mem_field i y).mpr ?_,rfl⟩
  intro τ hτ
  obtain ⟨σ,h⟩ := AutoLift.exists_lift L τ
  apply (algebraMap E L).injective
  rw [← h]
  exact hg σ ((hu h i).trans (congrArg u hτ))

theorem image_degree [FiniteDimensional K E] (i : X) :
    Module.finrank K (t.separable (u i)) = Nat.card (t.orbit (u i)) := by
  rw [← image_field s t u hu i,← (IntermediateField.equivMap (s.field i)
    (IsScalarTower.toAlgHom K E L)).toLinearEquiv.finrank_eq,s.field_degree]
  exact Nat.card_congr (Set.BijOn.equiv u (orbit_bijOn s t u hu i))

end LabelAction
end
end PhaseTwo.OrbitFieldLabels
