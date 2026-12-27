import PhaseTwo.ManuscriptDegreesRational
import Extension2C.PoincareAlgebra

/-! # Polynomial criterion for reciprocity over commutative coefficient rings -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

open Polynomial

section
variable {R S : Type} [CommRing R] [CommRing S]

theorem coefficient_expand (p : R[X]) (i : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () i) (expand p) = p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,coeff_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,expand_C,map_pow,expand_X,
      MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_X_pow,coeff_C_mul_X_pow]
    simp

theorem expand_injective : Function.Injective (expand (R := R)) := by
  intro p q h
  ext i
  rw [←coefficient_expand,h,coefficient_expand]

theorem expand_map (v : R →+* S) (p : R[X]) :
    MvPowerSeries.map v (expand p) = expand (p.map v) := by
  apply Formal.ext
  intro i
  rw [MvPowerSeries.coeff_map,coefficient_expand,coefficient_expand,coeff_map]

theorem term_bound (e n : ℕ) :
    (((1-X^e)^n : R[X])).natDegree ≤ e*n := by
  rw [Nat.mul_comm e]
  refine natDegree_pow_le_of_le _ ((natDegree_sub_le _ _).trans (max_le ?_ (natDegree_X_pow_le _)))
  rw [natDegree_one]
  exact Nat.zero_le _

theorem term_reverse (e n : ℕ) :
    reflect (e*n) ((1-X^e)^n : R[X]) = (-(1-X^e))^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ,reflect_mul _ _ (term_bound e n)
      (show (1-X^e : R[X]).natDegree ≤ e from by simpa using term_bound (R := R) e 1),ih,
      reflect_sub,reflect_one,reflect_monomial,revAt_le (le_refl _),tsub_self,pow_zero,neg_sub]

theorem term_regular {e n : ℕ} (h : n ≤ e*n) (hn : Even n) :
    IsRegular ((1-X^e)^n : R[X]) := by
  by_cases he : e = 0
  · rw [he,zero_mul] at h
    rw [Nat.eq_zero_of_le_zero h,pow_zero]
    exact isRegular_one
  have hr := (monic_X_pow_sub_one (R := R) he).isRegular
  rw [←neg_sub (X^e) 1,hn.neg_pow]
  exact hr.pow n

theorem reflect_le (p : R[X]) {b : ℕ} (hp : p.natDegree ≤ b) (n : ℕ) :
    reflect (b+n) p = reflect b p * X^n := by
  simpa only [mul_one,reflect_one] using reflect_mul p (1 : R[X]) hp
    (show (1 : R[X]).natDegree ≤ n from by simp)

/-- Cross multiplication at one common degree bound represents the identity after
substitution of the inverse variable, even when the coefficient ring has zero divisors. -/
theorem transfer {e n b : ℕ} (h : n ≤ e*n) (he : Even n)
    (v : R →+* R) (p s a : R[X]) (hp : p.natDegree ≤ b) (hs : s.natDegree ≤ b)
    (ha : a.natDegree ≤ e*n-n) (hr : reflect (e*n-n) (a.map v) = a)
    (hf : s*a = (1-X^e)^n*p) :
    reflect b (p.map v) * s = X^n * p * reflect b (s.map v) := by
  let T : R[X] := (1-X^e)^n
  have ht : reflect (e*n) T = T := (term_reverse e n).trans (he.neg_pow _)
  have hm := congrArg (fun f : R[X] => f.map v) hf
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X] at hm
  have hh := congrArg (reflect (e*n+b)) hm
  rw [reflect_mul _ _ (term_bound e n) (natDegree_map_le.trans hp),ht] at hh
  have hl : reflect (e*n+b) (s.map v * a.map v) = reflect b (s.map v) * X^n * a := by
    rw [show e*n+b = (b+n)+(e*n-n) from by omega,
      reflect_mul _ _ ((natDegree_map_le.trans hs).trans (Nat.le_add_right b n)) (natDegree_map_le.trans ha),
      hr,reflect_le _ (natDegree_map_le.trans hs)]
  rw [hl] at hh
  apply (term_regular (R := R) h he).1
  change T * _ = T * _
  calc
    _ = (T * reflect b (p.map v)) * s := by rw [mul_assoc]
    _ = (reflect b (s.map v) * X^n * a) * s := by rw [← hh]
    _ = X^n * (s*a) * reflect b (s.map v) := by ring
    _ = T * (X^n * p * reflect b (s.map v)) := by rw [hf];unfold T;ring

end


end Rational

end
end PhaseTwo.ManuscriptDegrees
