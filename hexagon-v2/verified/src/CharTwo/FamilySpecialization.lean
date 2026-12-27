import CharTwo.FamilyReduction
import Frontier.ReesFamily

/-!
# Applying the lifting theorem to the actual Rees operator

The abstract regular-parameter theorem in Frontier requires a lifting
condition on cohomology classes. The isomorphism specified by the symbol
formula supplies this condition for the full (inhomogeneous) complex.
-/
namespace CharTwo.Symbol
open Frontier.Tate
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 800000

namespace Comparison
variable {K A : Type} [Field K] [CommRing A] [CharP A 2] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} {h : Tangent s m} (e : Comparison K h)
include e

open Family

theorem lift_full_class (x : (h.differential K).H) :
    ∃ (z : Rees K (adic m)) (a : (h.differential K).cycles),
      h.operator K z = 0 ∧ special K (adic m) z = a.val ∧ (h.differential K).cls a = x := by
  induction x using h.piece_induction K with
  | zero => exact ⟨0,0,map_zero _,map_zero _,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨z,a,hz,ha,rfl⟩ := hx
    obtain ⟨w,b,hw,hb,rfl⟩ := hy
    exact ⟨z+w,a+b,by rw [map_add,hz,hw,zero_add],by rw [map_add,ha,hb]; rfl,map_add _ _ _⟩
  | hom q x hx =>
    obtain ⟨a,ha,he⟩ := e.lift_class hx
    exact ⟨liftTerm K (adic m) q a.val ha,h.cycle K a ha,h.operator_lift_fixed K a ha,
      special_lift K (adic m) ha,he⟩

theorem family : Frontier.Rees.Family (t K (adic m)) (special K (adic m)).toRingHom
    (h.operator K).toAddMonoidHom h.delta where
  regular := (filtration K (adic m)).parameter_regular
  onto := special_surjective K _
  fiber := special_zero K _
  linear := h.operator_t K
  complex := h.operator_sq K
  reduction := h.special_operator K
  symbols := by
    intro a ha
    let z : (h.differential K).cycles := ⟨a,ha⟩
    obtain ⟨b,c,hb,hc,he⟩ := e.lift_full_class ((h.differential K).cls z)
    obtain ⟨w,hw⟩ := (h.differential K).cls_eq_iff.mp he.symm
    refine ⟨b,w,hb,?_⟩
    change a = special K (adic m) b + (h.differential K).d w
    rw [hc,hw,add_sub_cancel]

theorem lift_full_cycle (x : Gr (adic m)) (hx : h.delta x = 0) :
    ∃ z : Rees K (adic m), h.operator K z = 0 ∧ special K (adic m) z = x :=
  e.family.lift x hx

theorem saturation (n : ℕ) (a : Rees K (adic m)) :
    (∃ b, h.operator K b = t K (adic m) ^ n * a) ↔ ∃ b, h.operator K b = a :=
  e.family.saturation n a

end Comparison
end
end CharTwo.Symbol
