import PhaseTwo.NormalFieldOrbit

/-! # A generic-orbit criterion for the literal normalizations of both reductions -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
open Algebra.TensorProduct
open DefectGood

def Criterion (X : G.AlgebraAction B) : Prop :=
  ∀ (a b : B), b ≠ 0 → (Regular X a b ↔
    ∃ z : Norm B, z * toNorm K B b = toNorm K B a)

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] (red : G.Reductive)

theorem model_criterion {y : B →ₐ[K] K}
    (h : Normalizes X (modelAction X y red.smooth) (inclusion X y red.smooth)) :
    Criterion X := by
  let := h.domain
  let := red.domain
  let i := inclusion X y red.smooth
  obtain ⟨e,he⟩ := Rep.normalization_equiv h
  have h₀ (z : Norm B) (a b : B) : z * toNorm K B b = toNorm K B a ↔ e z * i b = i a := by
    rw [← e.injective.eq_iff,map_mul]
    exact by rw [show e (toNorm K B b) = i b from he b,show e (toNorm K B a) = i a from he a]
  intro a b hb
  constructor
  · intro hu
    have hinj : Function.Injective (X.orbitAt y) := fun _ _ h₁ => h.injective (Subtype.ext h₁)
    obtain ⟨c,hc⟩ := hu.orbit (G.separating_of_smooth red.smooth) hinj
    have hm : c ∈ model X y :=
      cancel_stationary c (x := i b) (y := i a) ((map_ne_zero_iff _ h.injective).mpr hb) hc
    obtain ⟨z,hz⟩ := e.surjective ⟨c,hm⟩
    exact ⟨z,(h₀ z a b).mpr (by rw [hz]; exact Subtype.ext hc)⟩
  rintro ⟨z,hz⟩
  exact regular_of_fraction (Y := modelAction X y red.smooth)
    ⟨h.target,h.injective,h.equivariant,h.birational,h.integral⟩ ((h₀ _ _ _).mp hz)

theorem criteria :
    Criterion (G.coneAction red.smooth) ∧ Criterion (G.involutionAction red.smooth) := by
  let := red.domain
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p,_,he⟩ := rc.extend red
  obtain ⟨_,_,o,_⟩ := cascade_rows red rc he
  exact ⟨model_criterion red (model_normalizes red o.lie),
    model_criterion red (model_normalizes red o.group)⟩

end PhaseTwo.NormalField
