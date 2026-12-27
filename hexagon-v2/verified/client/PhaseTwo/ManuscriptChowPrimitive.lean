import PhaseTwo.ManuscriptChowIntegral

/-!
# One chart which works over both end points
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Polynomial
variable [Infinite F] [Algebra F[X] A] [Module.IsTorsionFree F[X] A]

omit [Infinite F] in
theorem primitive_at {p : Polynomial F[X]} (hp : p.IsPrimitive) (a : F) :
    p.map (evalRingHom a) ≠ 0 := by
  intro h
  have ht : C (X - C a) ∣ p := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply dvd_iff_isRoot.mpr
    change eval a (p.coeff i) = 0
    have hh := congrArg (fun q : F[X] => q.coeff i) h
    rw [coeff_map,coeff_zero] at hh
    exact hh
  have hu := (hp _ ht).map (evalRingHom a)
  simp only [map_sub,coe_evalRingHom,eval_X,eval_C,sub_self,not_isUnit_zero] at hu

theorem primitive_regular {p : Polynomial F[X]} (hp : p.IsPrimitive) :
    ∃ c : F, eval 0 (eval (C c) p) ≠ 0 ∧ eval 1 (eval (C c) p) ≠ 0 := by
  let q := fun a : F => p.map (evalRingHom a)
  have hq : q 0 * q 1 ≠ 0 := mul_ne_zero (primitive_at hp 0) (primitive_at hp 1)
  have he (a c : F) : eval c (q a) = eval a (eval (C c) p) := by
    have hh := eval_map_apply (p := p) (evalRingHom a) (C c)
    simpa only [coe_evalRingHom,eval_C] using hh
  by_contra! h
  apply hq
  apply eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro c _
  change eval c (q 0 * q 1) = eval c 0
  rw [eval_mul,he,he,eval_zero]
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (h c))

def RegularAtEnds (r : F[X]) : Prop := eval 0 r ≠ 0 ∧ eval 1 r ≠ 0

theorem step {x : A} (hx : IsAlgebraic F[X] x) :
    ∃ (v : A) (c r : F[X]), RegularAtEnds r ∧ IsIntegral F[X] v ∧ IsIntegral F[X] (v*x) ∧
      v * (x - algebraMap F[X] A c) = algebraMap F[X] A r := by
  obtain ⟨p,hp,he⟩ := hx
  have h : aeval x p.primPart = 0 := by
    have hc : p.content ≠ 0 := (content_eq_zero_iff.not).mpr hp
    rw [p.eq_C_content_mul_primPart,map_mul,aeval_C,← Algebra.smul_def] at he
    exact (smul_eq_zero.mp he).resolve_left hc
  obtain ⟨c,hc⟩ := primitive_regular p.isPrimitive_primPart
  obtain ⟨v,hv,hu,hh⟩ := scaled_inverse h (C c)
  exact ⟨v,C c,_,hc,hv,hu,hh⟩

end
end PhaseTwo.ManuscriptChow
