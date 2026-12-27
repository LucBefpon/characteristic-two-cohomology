import PhaseTwo.IsotypicChange
import PhaseTwo.GaloisCommutantDefinition

/-! # A coordinate model for the semilinear Galois action on a finite layer -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 240000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {j : J.Isomorphism (H.extendField E)}
open HeightField
variable {R : Type} [CommRing R] [Algebra K R]
namespace Change
open GaloisAction
variable (p : Change j V W) (b : R ≃ₗ[K] M)

/-- Only the additive and scalar structures of R enter the comparison. -/
def model : E ⊗[K] R ≃ₗ[E] N := (LinearEquiv.baseChange K E R M b).trans p.e

theorem model_tmul (c : E) (x : R) :
    p.model b (c ⊗ₜ[K] x) = p.e (c ⊗ₜ[K] b x) := rfl

theorem model_action (u : H.Dual) (x : E ⊗[K] R) :
    W.action (j.inv.dual (upperDual E u)) (p.model b x) =
      p.model b ((b.symm.conj (V.action u)).baseChange E x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [p.model_tmul,p.action,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,p.model_tmul,
      LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]

theorem model_conj (u : H.Dual) :
    (p.model b).symm.conj (W.action (j.inv.dual (upperDual E u))) =
      (b.symm.conj (V.action u)).baseChange E := by
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,p.model_action,LinearEquiv.symm_apply_apply]

def transform (σ : E ≃ₐ[K] E) (T : Module.End E N) : Module.End E N :=
  (p.model b).conj (conjugate σ ((p.model b).symm.conj T))

theorem transform_one (T : Module.End E N) : p.transform b 1 T = T := by
  rw [transform,GaloisAction.conjugate_one,LinearEquiv.conj_conj_symm]

theorem transform_mul (σ τ : E ≃ₐ[K] E) (T : Module.End E N) :
    p.transform b (σ * τ) T = p.transform b σ (p.transform b τ T) := by
  rw [transform,GaloisAction.conjugate_mul,transform,transform,LinearEquiv.conj_symm_conj]

theorem transform_comp (σ : E ≃ₐ[K] E) (T U : Module.End E N) :
    p.transform b σ (T.comp U) = (p.transform b σ T).comp (p.transform b σ U) := by
  rw [transform,LinearEquiv.conj_comp,GaloisAction.conjugate_comp,LinearEquiv.conj_comp]
  rfl

theorem transform_commute (σ : E ≃ₐ[K] E) {T U : Module.End E N} (h : Commute T U) :
    Commute (p.transform b σ T) (p.transform b σ U) := by
  change (p.transform b σ T).comp (p.transform b σ U) = (p.transform b σ U).comp (p.transform b σ T)
  rw [← p.transform_comp,← p.transform_comp]
  exact congrArg (p.transform b σ) h.eq

theorem transform_action (σ : E ≃ₐ[K] E) (u : H.Dual) :
    p.transform b σ (W.action (j.inv.dual (upperDual E u))) =
      W.action (j.inv.dual (upperDual E u)) := by
  rw [transform,p.model_conj,GaloisBlock.System.conjugate_base,← p.model_conj,LinearEquiv.conj_conj_symm]

theorem transform_rational (σ : E ≃ₐ[K] E) {T : Module.End E N} (h : W.Intertwines W T) :
    W.Intertwines W (p.transform b σ T) := by
  apply (rational_iff j _).mpr
  intro u x
  have hm : Commute (W.action (j.inv.dual (upperDual E u))) T :=
    LinearMap.ext ((rational_iff j _).mp h u)
  have hc := p.transform_commute b σ hm
  rw [p.transform_action] at hc
  exact LinearMap.congr_fun hc.eq x

theorem transform_central (σ : E ≃ₐ[K] E) {T : Module.End E N}
    (h : ∀ U, W.Intertwines W U → Commute T U) (Z : Module.End E N) (hz : W.Intertwines W Z) :
    Commute (p.transform b σ T) Z := by
  have he := p.transform_commute b σ (h _ (p.transform_rational b σ⁻¹ hz))
  rwa [← p.transform_mul,mul_inv_cancel,p.transform_one] at he

end Change
end
end PhaseTwo.Isotypic
