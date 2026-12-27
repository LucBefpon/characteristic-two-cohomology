import RealizationPinActions

/-! # Recovering parameter actions from the differential in characteristic zero -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {M : Type} [AddCommGroup M] [Module L M] (V : H.Representation M)
open Polynomial
variable [IsAlgClosed L] {a : D.P} (sep : H.separating) (p : D.Parameter a)

include sep in
theorem orbit_derivative (f : Module.Dual L M) (x : M) :
    derivative (p.path.eval (V.coeff f x)) = p.path.eval (V.coeff f (step V p x)) := by
  rw [← pathDerivative sep]
  apply congrArg p.path.eval
  apply sep
  intro u
  have he : H.regularL u⁻¹ (V.coeff f x) = V.coeff (f.comp (V.onPoints u)) x := by
    apply sep
    intro y
    rw [← H.regular_apply,H.regular_left,inv_inv,V.regular_coeff,map_mul,mul_apply_eq_comp,
      ← H.regular_apply,V.regular_coeff]
    rfl
  rw [← H.regular_apply,Cartier.value sep,he,V.coeff_eval,← H.regular_apply,V.regular_coeff]
  rfl

include sep in
theorem orbit_coeff (f : Module.Dual L M) (x : M) (n : ℕ) :
    (p.path.eval (V.coeff f x)).coeff n * (n.factorial : L) = f ((step V p ^ n) x) := by
  induction n generalizing x with
  | zero =>
    rw [coeff_zero_eq_eval_zero,← Point.specializeAt_eval,p.path_at,p.zero,← H.regular_apply,
      V.regular_coeff,map_one,one_apply_eq_self,Nat.factorial_zero,Nat.cast_one,mul_one,
      pow_zero,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,← ih,← orbit_derivative V sep,coeff_derivative,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    ring

variable [CharZero L]
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data}
variable {N : Type} [AddCommGroup N] [Module L N] (W : H'.Representation N)

theorem moment_test {b : D'.P} (s : H.separating) (s' : H'.separating)
    (p : D.Parameter a) (q : D'.Parameter b) (f : Module.Dual L M) (k : Module.Dual L N)
    (x : M) (y : N) (h : ∀ n : ℕ, f ((step V p ^ n) x) = k ((step W q ^ n) y)) (t : L) :
    f (V.onPoints (p.u t) x) = k (W.onPoints (q.u t) y) := by
  have he : p.path.eval (V.coeff f x) = q.path.eval (W.coeff k y) := by
    ext n
    apply mul_right_cancel₀ (show (n.factorial : L) ≠ 0 from by exact_mod_cast n.factorial_ne_zero)
    rw [orbit_coeff V s,orbit_coeff W s',h]
  rw [← V.regular_coeff,← W.regular_coeff,H.regular_apply,H'.regular_apply,
    ← p.path_at,← q.path_at,Point.specializeAt_eval,Point.specializeAt_eval,he]

theorem flow_stable (s : H.separating) (S : Submodule L M)
    (h : ∀ x ∈ S, step V p x ∈ S) (t : L) (x : M) (hx : x ∈ S) :
    V.onPoints (p.u t) x ∈ S := by
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro f
  have hh (n : ℕ) : (step V p ^ n) x ∈ S := by
    induction n with
    | zero => rwa [pow_zero,one_apply_eq_self]
    | succ n ih => rw [pow_succ',mul_apply_eq_comp];exact h _ ih
  have he := moment_test V V s s p p (f.comp S.mkQ) 0 x x
    (fun n => by rw [LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr (hh n),map_zero,LinearMap.zero_apply]) t
  exact he

theorem flow_map {b : D'.P} (s : H.separating) (s' : H'.separating)
    (p : D.Parameter a) (q : D'.Parameter b) (u : M →ₗ[L] N)
    (h : ∀ x, u (step V p x) = step W q (u x)) (t : L) (x : M) :
    u (V.onPoints (p.u t) x) = W.onPoints (q.u t) (u x) := by
  have hh (n : ℕ) : u ((step V p ^ n) x) = (step W q ^ n) (u x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h,ih]
  apply Representation.dual_ext (K := L)
  intro f
  exact moment_test V W s s' p q (f.comp u) f x (u x)
    (fun n => congrArg f (hh n)) t

#print axioms orbit_coeff
#print axioms flow_stable
#print axioms flow_map
end PhaseTwo.Manuscript.Forms.Comparison
