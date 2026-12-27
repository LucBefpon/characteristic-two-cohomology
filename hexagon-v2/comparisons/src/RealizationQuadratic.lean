import CharTwo.SymbolDominance
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # Quadratic interpolation for the Gauss identity -/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open CharTwo CharTwo.AffineGroup Polynomial
set_option autoImplicit false

variable {L : Type} [Field L] [Infinite L]

theorem gaussQuadratic {f q : L[X]} (h : ∀ z : Lˣ,
    f.eval (z : L) = (z : L)^2 * q.eval (↑(z⁻¹) : L)) (t : L) :
    q.eval t = q.eval 0 + t * (q.eval 1 - q.eval 0 - f.eval 0) + t^2 * f.eval 0 := by
  let p := q - X^2 * C (f.eval 0)
  obtain ⟨r,hr⟩ := X_dvd_iff.mpr
    (show (f - C (f.eval 0)).coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,eval_sub,eval_C,sub_self])
  have hd : p.natDegree ≤ 1 := by
    by_cases hp : p = 0
    · rw [hp,natDegree_zero]
      decide
    have he (z : Lˣ) : p.eval (z : L) = (↑(z ^ (1 : ℤ)) : L) * r.eval (↑(z⁻¹) : L) := by
      have hh := congrArg (eval (↑(z⁻¹) : L)) hr
      rw [eval_sub,eval_C,eval_mul,eval_X,h,inv_inv] at hh
      have hu := congrArg ((z : L)^2 * ·) hh
      have hz : (z : L) * (↑(z⁻¹) : L) = 1 := z.val_inv
      rw [mul_sub,← mul_assoc,← mul_pow,hz,one_pow,one_mul,
        ← mul_assoc ((z : L)^2) (↑(z⁻¹) : L),pow_two,mul_assoc (z : L) (z : L) (↑(z⁻¹) : L),
        hz,mul_one] at hu
      dsimp only [p]
      rw [eval_sub,eval_mul,eval_pow,eval_X,eval_C,zpow_one,pow_two]
      exact hu
    have := poly_reciprocal_degree hp he
    omega
  obtain ⟨a,b,hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  have eq (x : L) : q.eval x - x^2 * f.eval 0 = a*x+b := by
    have he := congrArg (eval x) hab
    dsimp only [p] at he
    rwa [eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_add,eval_mul,eval_C,eval_X,eval_C] at he
  rw [sub_eq_iff_eq_add.mp (eq t),sub_eq_iff_eq_add.mp (eq 0),sub_eq_iff_eq_add.mp (eq 1)]
  ring

#print axioms gaussQuadratic

end PhaseTwo.Manuscript.Forms.Realization
