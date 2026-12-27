import CharTwo.VertexFOperator
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Adjoining a variable to an algebra with an exhaustive operator

An additive splitting on coefficients, followed by thinning the
exponents to one congruence class, is linear for the same Frobenius
power. A large power isolates a chosen leading coefficient.
-/
namespace CharTwo.Vertex.FRegular
noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {R : Type} [CommRing R] {f : R →+ R} {e a : ℕ}


theorem Exhaustive.large (h : Exhaustive f) {x : R} (hx : x ≠ 0) (n : ℕ) :
    ∃ (e : ℕ) (g : R →+ R), n < 2^e ∧ FLinear e g ∧ g x = 1 := by
  obtain ⟨b,hb⟩ := h.onto
  let u := f.comp (AddMonoidHom.mulRight b)
  have hu : FLinear 1 u := h.linear.scale b
  have h1 : u 1 = 1 := by change f (1*b) = 1; rwa [one_mul]
  have hn : iterate u n 1 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ,ih,h1]
  obtain ⟨d,t,ht⟩ := h.reaches x hx
  exact ⟨n+d,_,(Nat.le_add_right n d).trans_lt Nat.lt_two_pow_self,
    (hu.iter n).comp ((h.linear.iter d).scale t),
    (congrArg (iterate u n) ht).trans hn⟩

theorem polynomial_ext {p q : Polynomial R} (h : ∀ n, p.coeff n = q.coeff n) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

namespace Thin

theorem inj (e a : ℕ) : Function.Injective (fun n : ℕ => a + 2^e*n) :=
  fun _ _ h => Nat.mul_left_cancel (by positivity : 0 < 2^e) (Nat.add_left_cancel h)

def read (e a : ℕ) (f : R →+ R) (p : Polynomial R) : Polynomial R :=
  AddMonoidAlgebra.ofCoeff
    ((p.coeff.comapDomain (fun n => a + 2^e*n) (inj e a).injOn).mapRange f (map_zero f))

theorem coeff_read (e a : ℕ) (f : R →+ R) (p : Polynomial R) (n : ℕ) :
    (read e a f p).coeff n = f (p.coeff (a + 2^e*n)) := rfl

def op (e a : ℕ) (f : R →+ R) : Polynomial R →+ Polynomial R where
  toFun := read e a f
  map_zero' := polynomial_ext fun n => by rw [coeff_read,coeff_zero,map_zero,coeff_zero]
  map_add' p q := polynomial_ext fun n => by simp only [coeff_read,coeff_add,map_add]

theorem coeff_op (p : Polynomial R) (n : ℕ) :
    (op e a f p).coeff n = f (p.coeff (a + 2^e*n)) := coeff_read e a f p n

theorem variable_mul (ha : a < 2^e) (p : Polynomial R) :
    op e a f (X^(2^e)*p) = X * op e a f p := by
  apply polynomial_ext
  intro n
  rw [coeff_op]
  cases n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,coeff_X_pow_mul',ite_eq_right (not_le.mpr ha),map_zero]
    rw [← pow_one (X : Polynomial R),coeff_X_pow_mul',ite_eq_right (by decide)]
  | succ n =>
    rw [Nat.mul_succ,← add_assoc,coeff_X_pow_mul,coeff_X_mul,coeff_op]

theorem linear [CharP R 2] (hf : FLinear e f) (ha : a < 2^e) :
    FLinear e (op e a f) := by
  intro x p
  induction x using Polynomial.induction_on with
  | C r =>
    apply polynomial_ext
    intro n
    rw [coeff_op,← map_pow,coeff_C_mul,hf,coeff_C_mul,coeff_op]
  | add x y hx hy => rw [add_pow_char_pow,add_mul,map_add,hx,hy,add_mul]
  | monomial n r ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ X,mul_pow,mul_assoc,variable_mul ha,ih,← mul_assoc]

theorem isolates (p : Polynomial R) (ht : p.natDegree < 2^e) :
    op e p.natDegree f p = C (f p.leadingCoeff) := by
  apply polynomial_ext
  intro n
  rw [coeff_op,coeff_C]
  cases n with
  | zero => rw [mul_zero,add_zero,ite_eq_left rfl]; rfl
  | succ n =>
    have hp : 0 < 2^e*(n+1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero,ite_eq_right (Nat.succ_ne_zero _)]

end Thin

theorem Exhaustive.polynomial [CharP R 2] (h : Exhaustive f) : Strong (Polynomial R) := by
  intro p hp
  obtain ⟨e,g,he,hg,h1⟩ := h.large (Polynomial.leadingCoeff_ne_zero.mpr hp) p.natDegree
  exact ⟨e,_,Thin.linear hg he,(Thin.isolates p he).trans ((congrArg C h1).trans (map_one _))⟩

end
end CharTwo.Vertex.FRegular
