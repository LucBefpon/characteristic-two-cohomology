import PhaseTwo.NormalFieldDenominator
import PhaseTwo.NormalFieldAction

/-! # Regularity descends coefficient by coefficient over algebraic field extensions -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {X' : (G.extendField L).AlgebraAction U} {Y' : (G.extendField L).AlgebraAction W}
open Algebra.TensorProduct

variable (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x))

include hx

theorem regular_extend {a b : B} (h : Regular X a b) : Regular X' (f a) (f b) := by
  obtain ⟨d,t,hd,ht⟩ := h
  refine ⟨f d,hb.coactionMap A t,(map_ne_zero_iff _ hb.injective).mpr hd,?_⟩
  have h₁ := congrArg (hb.coactionMap A) ht
  rw [map_mul,map_mul,hb.coactionMap_tmul] at h₁
  rw [hx,hx]
  exact h₁

variable [IsDomain U] [IsDomain B] [Algebra.IsIntegral K L]

theorem regular_part {a : U} {b : B} (h : Regular X' a (f b)) (u : L →ₗ[K] K) :
    Regular X (hb.part u a) b := by
  obtain ⟨d,t,hd,ht⟩ := h
  obtain ⟨e,w,he,hw⟩ := denominator hb hd
  let r := coaction_extends hb A
  let t' := (w ⊗ₜ[L] (1 : L ⊗[K] A)) * t
  have h₁ : t' * X'.ρ (f b) = X'.ρ a * hb.coactionMap A (e ⊗ₜ[K] 1) := by
    rw [show t' = _ * _ from rfl,mul_assoc,ht,← mul_assoc,tmul_mul_tmul,mul_comm w,
      hw,one_mul,mul_comm,hb.coactionMap_tmul]
    rfl
  have h₂ := congrArg (r.part u) h₁
  rw [hx,r.part_mul,r.part_mul,hb.part_natural r X.ρ X'.ρ hx] at h₂
  exact ⟨e,r.part u t',he,h₂.trans (mul_comm _ _)⟩

end PhaseTwo.NormalField
