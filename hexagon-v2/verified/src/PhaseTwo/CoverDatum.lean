import PhaseTwo.CoverPatch
import PhaseTwo.CoverNil

/-!
# Descent map on the coordinate algebra of the covering group

The first copy of the extension field supplies the algebra structure.
The map is the identity on coordinates from the original target. On
each field specialization it is the unique semilinear lift.
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

def ground (π : Y.Hom (H.extendField L)) : A →ₐ[K] B :=
  (π.pull.restrictScalars K).comp includeRight

def changed (π : Y.Hom (H.extendField L)) : L ⊗[K] A →ₐ[L] L ⊗[K] B :=
  Algebra.TensorProduct.map (AlgHom.id L L) (ground π)

theorem changed_tmul (π : Y.Hom (H.extendField L)) (c : L) (a : A) :
    changed π (c ⊗ₜ[K] a) = c ⊗ₜ[K] π.pull (1 ⊗ₜ[K] a) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

theorem changed_eval (t : Lift π σ) (z : L ⊗[K] A) :
    specialize σ B (changed π z) = t.auto (π.pull z) := by
  rw [transform]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul l a =>
    rw [changed_tmul,specialize_tmul,coefficients_apply,← Algebra.smul_def,← map_smul,
      TensorProduct.smul_tmul',smul_eq_mul,mul_one]

structure Datum (π : Y.Hom (H.extendField L)) where
  action : ∀ σ : L ≃ₐ[K] L, Lift π σ
  δ : B →ₐ[L] L ⊗[K] B
  over : δ.comp π.pull = changed π
  eval : ∀ (σ : L ≃ₐ[K] L) (b : B), specialize σ B (δ b) = (action σ).auto b

variable [Normal K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]

theorem datum (hπ : SchemeCover π) (hp : Etale.Certificate π.pull) : Nonempty (Datum π) := by
  let t := fun σ => Classical.choice (lifts hπ σ)
  obtain ⟨d,hd,he⟩ := patch hp (changed π)
    (fun σ : L ≃ₐ[K] L => (specialize σ B).toRingHom)
    (fun σ => (t σ).auto.toAlgHom.toRingHom)
    (fun σ => changed_eval (t σ))
    (fun x h => nil_detect (fun σ => by rw [show specialize σ B x = 0 from h σ]; exact IsNilpotent.zero))
    (by
      intro b
      obtain ⟨s,hs,h⟩ := continuous hπ hp t b
      exact interpolate (fun σ => (t σ).auto b) s hs h)
  exact ⟨t,d,hd,he⟩

omit [Normal K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B] in
theorem Datum.base (d : Datum π) (a : A) :
    d.δ (π.pull (1 ⊗ₜ[K] a)) = 1 ⊗ₜ[K] π.pull (1 ⊗ₜ[K] a) :=
  (DFunLike.congr_fun d.over _).trans (changed_tmul _ _ _)

omit [Normal K L] in
theorem Datum.law (d : Datum π) (hπ : SchemeCover π) (b : B) :
    specialize (AlgEquiv.refl : L ≃ₐ[K] L) B (d.δ b) = b :=
  (d.eval _ b).trans (action_one hπ _ b)

end
end PhaseTwo.CoverField
