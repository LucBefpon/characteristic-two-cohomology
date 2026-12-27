import PhaseTwo.ManuscriptVolumePerfect

/-!
# Passing from an alternating multiderivation to normalized partials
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

variable {J : (ι → R) → R}

structure Jacobian (B : Type) [CommRing B] [Algebra B R] (J : (ι → R) → R) : Prop where
  add : ∀ x i a b, J (Function.update x i (a+b)) =
    J (Function.update x i a) + J (Function.update x i b)
  mul : ∀ x i a b, J (Function.update x i (a*b)) =
    a * J (Function.update x i b) + b * J (Function.update x i a)
  constant : ∀ x i (b : B), J (Function.update x i (algebraMap B R b)) = 0
  repeat' : ∀ x i j, i ≠ j → J (Function.update x i (x j)) = 0

namespace Jacobian

variable [CharP R 2] (h : Jacobian B J)

def partialMap (h : Jacobian B J) (x : ι → R) (i : ι) : R →+ R where
  toFun a := J (Function.update x i a)
  map_add' := h.add x i
  map_zero' := by simpa only [map_zero] using h.constant x i 0

include h in
theorem coordinate (x : ι → R) (i : ι) :
    ∃ u : E →ₗ[K] E, (∀ a b, u (a*b) = u a * b + a * u b) ∧
      ∀ r : R, u (algebraMap R E r) = (algebraMap R E (J x))⁻¹ *
        algebraMap R E (J (Function.update x i r)) := by
  let d := h.partialMap x i
  have hd : Leibniz d := h.mul x i
  let v := Jacobson.extend E d hd
  have h₁ : Leibniz v := extend_leibniz E d hd
  have h₂ (b : B) (z : E) : v (algebraMap B E b * z) = algebraMap B E b * v z := by
    have hn : d (algebraMap B R b) = 0 := h.constant x i b
    rw [h₁,IsScalarTower.algebraMap_apply B R E,show v _ = _ from extend_map E d hd
      (algebraMap B R b),hn,map_zero,mul_zero,add_zero]
  obtain ⟨q,hq⟩ := extend_linear (K := K) v h₂
  refine ⟨(algebraMap R E (J x))⁻¹ • q,fun a b => ?_,fun r => ?_⟩
  · simp only [LinearMap.smul_apply,smul_eq_mul,hq,h₁ a b]
    ring
  rw [LinearMap.smul_apply,smul_eq_mul,hq,show v _ = _ from extend_map E d hd r]
  rfl

end Jacobian

end
end PhaseTwo.ManuscriptVolume
