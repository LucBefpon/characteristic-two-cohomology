import PhaseTwo.ManuscriptPicardSplit
import PhaseTwo.DefectGoodTorus
import Mathlib.Algebra.Polynomial.Derivative

/-!
# A differential test on a one-parameter orbit

If a rank-one matrix obtained from an invertible ideal has all
entries of zero derivative, the same is true of any two polynomial
factors. Indeed each factor divides its own derivative.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

open CharTwo CharTwo.AffineGroup CharTwo.Symbol.RationalPath

variable {I J : Submodule R L}

omit [Algebra K R] in
theorem flat_derivative (h : I*J = 1) (f : R →+* K[X]) (u : I → K[X]) (v : J → K[X])
    (hf : ∀ i j, f (pair h i j) = u i * v j)
    (hp : ∀ i j, derivative (f (pair h i j)) = 0) :
    (∀ i, derivative (u i) = 0) ∧ ∀ j, derivative (v j) = 0 := by
  have hd (p : K[X]) (hh : ∀ i j, p ∣ p.derivative * f (pair h i j)) : p.derivative = 0 := by
    let P : Ideal K[X] :=
      { carrier := {q | p ∣ p.derivative * q}
        zero_mem' := by change p ∣ _; rw [mul_zero]; exact dvd_zero _
        add_mem' := by
          intro a b ha hb
          change p ∣ _
          rw [mul_add]
          exact dvd_add ha hb
        smul_mem' := by
          intro c a ha
          change p ∣ _
          rw [smul_eq_mul,mul_left_comm]
          exact dvd_mul_of_dvd_right ha _ }
    have he : p ∣ p.derivative * 1 := generate h f P hh
    rw [mul_one] at he
    by_contra hn
    exact (degree_derivative_lt (ne_zero_of_dvd_ne_zero hn he)).not_ge (degree_le_of_dvd he hn)
  have hh (i j) : (u i).derivative * v j = -(u i * (v j).derivative) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← derivative_mul,← hf,hp]
  constructor
  · intro x
    apply hd
    intro i j
    rw [hf,mul_left_comm,hh]
    exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_right _ _)) _
  intro y
  apply hd
  intro i j
  rw [hf,← mul_assoc,mul_comm _ (u i),← neg_eq_iff_eq_neg.mpr (hh i y)]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_left _ _)) _

theorem first_scaled (p : K[X]) (z : K) :
    First (fun t => p.eval (z * (unitLine 1 t : K))) (p.eval z)
      (z * p.derivative.eval z) := by
  have hx : First (fun t : K => z * (unitLine 1 t : K)) z z := by
    simpa using (First.constant z).mul (unitLine_first 1)
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [eval_C,derivative_C,eval_zero,mul_zero]
    exact First.constant _
  | add p q hp hq =>
    simp only [eval_add,map_add,mul_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one]
    simp only [eval_add,eval_mul,eval_X] at ih ⊢
    convert ih.mul hx using 1
    ring

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Infinite K] {v : G.lie} {P : Kˣ →* G.Point K}

theorem velocity (sep : G.separating) (hv : HasVelocity (fun t => P (unitLine 1 t)) v)
    (g : G.Point K) (a : A) (p : K[X]) (hp : ∀ z : Kˣ, p.eval (z : K) = (g*P z).eval a)
    (z : Kˣ) :
    (g*P z).eval (Cartier.field G v a) = z.val * p.derivative.eval (z : K) := by
  rw [← G.regular_apply,Cartier.value sep]
  let b := G.regularL (g*P z)⁻¹ a
  have he (t : G.Point K) : t.eval b = (g*P z*t).eval a := by
    rw [show b = _ from rfl,← G.regular_apply,G.regular_left,inv_inv,G.regular_apply]
  have hc : G.ε b = p.eval (z : K) := by
    rw [hp,← mul_one (g*P z),← he,Point.one_eval,Algebra.algebraMap_self_apply]
  apply (hv b).unique
  rw [hc]
  have hm : (fun t => (P (unitLine 1 t)).eval b) =
      (fun t => p.eval (z.val * (unitLine 1 t : K))) := by
    funext t
    rw [he,mul_assoc,← map_mul,← hp,Units.val_mul]
  rw [hm]
  exact first_scaled p z

end PhaseTwo.ManuscriptPicard
