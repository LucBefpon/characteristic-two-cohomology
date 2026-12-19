import CharTwo.Affine
import Mathlib.Algebra.CharP.Two

/-!
# Conjugation of odd-order elements across a square-zero ideal

In a congruence kernel of exponent two, the product of differences
of matching powers plays the role of averaging over an odd cyclic
group. It is a word in the two elements, an important property for
matching several commuting elements.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}

section
variable {M N : Type} [Group M] [Group N]

def delta (x y : M) (k : ℕ) : M := y^k * (x^k)⁻¹

def average (x y : M) : ℕ → M
  | 0 => 1
  | k+1 => delta x y (k+1) * average x y k

theorem map_delta (f : M →* N) (x y : M) (k : ℕ) :
    f (delta x y k) = delta (f x) (f y) k := by simp only [delta,map_mul,map_pow,map_inv]

theorem map_average (f : M →* N) (x y : M) (k : ℕ) :
    f (average x y k) = average (f x) (f y) k := by
  induction k with
  | zero => rw [average,average,map_one]
  | succ k ih => rw [average,average,map_mul,map_delta,ih]

theorem delta_self (x : M) (k : ℕ) : delta x x k = 1 := mul_inv_cancel _

theorem average_self (x : M) (k : ℕ) : average x x k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [average,delta_self,ih,one_mul]

theorem commute_average {z x y : M} (hx : Commute z x) (hy : Commute z y) (k : ℕ) :
    Commute z (average x y k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih => exact ((hy.pow_right _).mul_right (hx.pow_right _).inv_right).mul_right ih

theorem delta_succ (x y : M) (k : ℕ) : delta x y (k+1) = y * delta x y k * x⁻¹ := by
  rw [delta,delta,pow_succ',pow_succ',mul_inv_rev]
  simp only [mul_assoc]

theorem average_eq {x y : M} (hc : ∀ k, Commute (delta x y k) (delta x y 1))
    (k : ℕ) : y * average x y k * x⁻¹ =
      delta x y (k+1) * (delta x y 1)⁻¹ ^ k * average x y k := by
  induction k with
  | zero => simp [average,delta]
  | succ k ih =>
    have he : (delta x y 1)⁻¹ = x*y⁻¹ := by simp [delta]
    calc
      _ = delta x y (k+1+1) * (delta x y 1)⁻¹ * (y * average x y k * x⁻¹) := by
        rw [average,delta_succ x y (k+1),he]
        simp only [mul_assoc,inv_mul_cancel_left]
      _ = _ := by
        rw [ih,average,pow_succ']
        simp only [mul_assoc]
        rw [((hc (k+1)).inv_right.pow_right k).left_comm]

theorem average_conj {x y : M} {n : ℕ} (hodd : Odd n) (hx : x^n = 1) (hy : y^n = 1)
    (hc : ∀ k, Commute (delta x y k) (delta x y 1)) (hs : delta x y 1 ^ 2 = 1) :
    average x y n * x * (average x y n)⁻¹ = y := by
  have hd : delta x y (n+1) = delta x y 1 := by
    simp only [delta,pow_succ,hy,hx,one_mul,pow_zero]
  have hp : (delta x y 1)⁻¹ ^ n = (delta x y 1)⁻¹ := by
    rw [inv_pow]
    obtain ⟨d,hd⟩ := hodd
    rw [hd,pow_succ,pow_mul,hs,one_pow,one_mul]
  have hh := average_eq hc n
  rw [hd,hp,mul_inv_cancel,one_mul] at hh
  exact (mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp hh).symm)
end

end
end CharTwo.Geometric
