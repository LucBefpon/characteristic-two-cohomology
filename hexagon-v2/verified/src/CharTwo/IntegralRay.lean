import CharTwo.IntegralRecurrence

/-!
# A uniform shift along a ray

Bigraded pieces inside an algebra are indexed by a shift and a power.
An element in degree one which lifts after a shift, and is integral
over the shift-zero terms, has *all* powers lifting after a single
fixed shift. The polynomial variable keeps track of the power.
-/
namespace CharTwo
open Polynomial
noncomputable section
set_option autoImplicit false

structure Ray (K A : Type) [Field K] [CommRing A] [Algebra K A] where
  piece : ℕ → ℕ → Submodule K A
  unit : ∀ k, (1:A) ∈ piece k 0
  mul : ∀ {k l n m : ℕ} {x y : A}, x ∈ piece k n → y ∈ piece l m → x*y ∈ piece (k+l) (n+m)

namespace Ray
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (D : Ray K A)
  {k l n : ℕ} {p q : A[X]} {x : A}

def Within (k : ℕ) (p : A[X]) : Prop := ∀ n, p.coeff n ∈ D.piece k n

theorem zero (k : ℕ) : D.Within k 0 := fun n => by rw [coeff_zero]; exact Submodule.zero_mem _

theorem add (hp : D.Within k p) (hq : D.Within k q) : D.Within k (p+q) := fun n => by
  rw [coeff_add]
  exact Submodule.add_mem _ (hp n) (hq n)

theorem product (hp : D.Within k p) (hq : D.Within l q) : D.Within (k+l) (p*q) := by
  intro i
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro u hu
  rw [← Finset.mem_antidiagonal.mp hu]
  exact D.mul (hp _) (hq _)

theorem mono (h : k ≤ l) (hx : x ∈ D.piece k n) : x ∈ D.piece l n := by
  have he := D.mul hx (D.unit (l-k))
  rwa [mul_one,Nat.add_sub_of_le h,add_zero] at he

theorem power (hx : x ∈ D.piece k 1) (i : ℕ) : x^i ∈ D.piece (i*k) i := by
  induction i with
  | zero => rw [pow_zero]; exact D.unit _
  | succ i ih => rw [pow_succ,Nat.succ_mul]; exact D.mul ih hx

theorem monomial (hx : x ∈ D.piece k n) : D.Within k (C x * X^n) := by
  intro i
  rw [coeff_C_mul_X_pow]
  split
  · next he => exact he.symm ▸ hx
  exact Submodule.zero_mem _

theorem constant (k : ℕ) (t : K) : D.Within k (algebraMap K A[X] t) := by
  have h := D.monomial ((D.piece k 0).smul_mem t (D.unit k))
  rw [Algebra.smul_def,mul_one,pow_zero,mul_one] at h
  exact h

def algebra : Subalgebra K A[X] where
  carrier := {p | D.Within 0 p}
  zero_mem' := D.zero 0
  one_mem' := by
    change D.Within 0 1
    simpa only [map_one] using D.constant 0 1
  algebraMap_mem' := D.constant 0
  add_mem' := D.add
  mul_mem' := fun hp hq => D.product hp hq

def shifted (k : ℕ) : Submodule D.algebra A[X] where
  carrier := {p | D.Within k p}
  zero_mem' := D.zero k
  add_mem' := D.add
  smul_mem' b _ hp := by
    have h := D.product (show D.Within 0 b.val from b.property) hp
    rw [zero_add] at h
    exact h

theorem generator (hx : x ∈ D.piece 0 1) : C x * X ∈ D.algebra := by
  have h := D.monomial hx
  rw [pow_one] at h
  exact h

theorem uniform (hx : x ∈ D.piece k 1) (hi : IsIntegral D.algebra (C x * X)) :
    ∃ l, ∀ n : ℕ, x^n ∈ D.piece l n := by
  obtain ⟨m,hm⟩ := integral_recurrence hi
  have low (i : ℕ) (h : i < m) : (C x * X)^i ∈ D.shifted (m*k) := by
    rw [mul_pow,← map_pow]
    exact D.monomial (D.mono (Nat.mul_le_mul_right k h.le) (D.power hx i))
  refine ⟨m*k,fun n => ?_⟩
  have hh : D.Within (m*k) ((C x * X)^n) := hm (D.shifted _) low n
  have he := hh n
  rwa [mul_pow,← map_pow,coeff_C_mul_X_pow,ite_eq_left rfl] at he

end Ray
end
end CharTwo
