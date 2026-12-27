import PhaseTwo.GaloisVectorRise

/-! # A split projection in the ambient algebra over the stabilizer field -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
open GaloisAction
open Label

theorem rise_stabilizer {i : I} {σ : E ≃ₐ[K] E} (hσ : s.move σ i = i)
    (x : s.field i ⊗[K] R) : permute σ (rise (s.field i) x) = rise (s.field i) x :=
  rise_fixed (s.field i) (fun _ hc => s.mem_field.mp hc σ hσ) x

theorem rise_project (i : I) (x : s.field i ⊗[K] R) : s.pr i (rise (s.field i) x) ∈ s.fixedSpace i := by
  refine ⟨s.pr_square _ _,fun σ hσ => ?_⟩
  rw [← s.move_pr,hσ,s.rise_stabilizer hσ]

def fixedProject (i : I) : (s.field i ⊗[K] R) →ₗ[s.field i] s.fixedSpace i :=
  (((s.pr i).restrictScalars (s.field i)).comp (rise (s.field i))).codRestrict
    (s.fixedSpace i) (s.rise_project i)

theorem fixedProject_apply (i : I) (x : s.field i ⊗[K] R) :
    (s.fixedProject i x).val = s.pr i (rise (s.field i) x) := rfl

theorem fixedProject_ground (i : I) (x : R) :
    s.fixedProject i ((1:s.field i) ⊗ₜ[K] x) = s.readFixed i x := by
  apply Subtype.ext
  rw [s.fixedProject_apply,rise_tmul]
  rfl

variable [FiniteDimensional K E] [IsGalois K E]

theorem fixedSpace_rise (i : I) (x : s.fixedSpace i) : x.val ∈ (rise (s.field i)).range :=
  mem_rise _ _ fun τ => x.property.2 _ (s.restrict_stabilizes _ τ)

def fixedEmbed (i : I) : s.fixedSpace i →ₗ[s.field i] (s.field i ⊗[K] R) :=
  (LinearEquiv.ofInjective _ (rise_injective (R := R) (s.field i))).symm.toLinearMap.comp
    ((s.fixedSpace i).subtype.codRestrict _ (s.fixedSpace_rise i))

theorem rise_fixedEmbed (i : I) (x : s.fixedSpace i) :
    rise (s.field i) (s.fixedEmbed i x) = x.val :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _ (rise_injective (R := R) (s.field i))).apply_symm_apply
    ⟨x.val,s.fixedSpace_rise i x⟩)

theorem fixedProject_fixedEmbed (i : I) (x : s.fixedSpace i) :
    s.fixedProject i (s.fixedEmbed i x) = x := by
  apply Subtype.ext
  rw [s.fixedProject_apply,s.rise_fixedEmbed,x.property.1]

theorem fixedEmbed_injective (i : I) : Function.Injective (s.fixedEmbed i) :=
  Function.LeftInverse.injective (s.fixedProject_fixedEmbed i)

theorem fixedEmbed_range (i : I) (x : s.field i ⊗[K] R) :
    x ∈ (s.fixedEmbed i).range ↔ s.pr i (rise (s.field i) x) = rise (s.field i) x := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [s.rise_fixedEmbed,y.property.1]
  intro hx
  refine ⟨s.fixedProject i x,rise_injective (s.field i) ?_⟩
  rw [s.rise_fixedEmbed,s.fixedProject_apply,hx]

end System
end
end PhaseTwo.GaloisBlock
