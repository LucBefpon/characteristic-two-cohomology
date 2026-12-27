import PhaseTwo.MultiplicityLocalEqual
import Mathlib.Algebra.Polynomial.Div

/-!
# The point ideal on a product with the affine line

Removing the constant coefficient and dividing by the indeterminate
lowers the order of vanishing by at most one.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]
open Polynomial
variable {x : R →ₐ[K] K}

def constant (K : Type) [Field K] [Algebra K R] : R[X] →ₐ[K] R where
  __ := constantCoeff
  commutes' c := by
    change constantCoeff (algebraMap K R[X] c) = _
    rw [Polynomial.algebraMap_apply,constantCoeff_apply,coeff_C_zero]

def line (x : R →ₐ[K] K) : R[X] →ₐ[K] K := x.comp (constant K)

theorem line_apply (x : R →ₐ[K] K) (p : R[X]) : line x p = x (p.coeff 0) := rfl

theorem line_C (x : R →ₐ[K] K) (a : R) : line x (C a) = x a := by
  rw [line_apply,coeff_C_zero]

theorem line_X (x : R →ₐ[K] K) : X ∈ RingHom.ker (line x) := by
  rw [RingHom.mem_ker,line_apply,coeff_X_zero,map_zero]

theorem line_const (x : R →ₐ[K] K) :
    (line x).comp (CAlgHom (R := K)) = x := AlgHom.ext (line_C x)

theorem line_const_order {n : ℕ} {a : R} (h : a ∈ (RingHom.ker x)^n) :
    C a ∈ (RingHom.ker (line x))^n := preserves_power (line_const x) n h

theorem line_order_const {n : ℕ} {p : R[X]} (h : p ∈ (RingHom.ker (line x))^n) :
    p.coeff 0 ∈ (RingHom.ker x)^n :=
  preserves_power (f := constant K) (y := x) rfl n h

theorem div_X (p : R[X]) : (X * p).divX = p := by
  ext i
  rw [coeff_divX,coeff_X_mul]

theorem div_product (p r : R[X]) :
    (p*r).divX = p.divX * r + C (p.coeff 0) * r.divX := by
  calc
    (p*r).divX = ((X * p.divX + C (p.coeff 0))*r).divX := by rw [X_mul_divX_add]
    _ = _ := by rw [add_mul,mul_assoc,divX_add,div_X,divX_C_mul]

theorem line_order_div {n : ℕ} {p : R[X]} (h : p ∈ (RingHom.ker (line x))^(n+1)) :
    p.divX ∈ (RingHom.ker (line x))^n := by
  induction n generalizing p with
  | zero => rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro a ha b hb
      rw [div_product]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_left _ _ hb
      have hc := line_const_order (line_order_const (n := 1) (x := x) (p := a)
        (by rwa [pow_one]))
      rw [pow_one] at hc
      rw [pow_succ']
      exact Ideal.mul_mem_mul hc (ih hb)
    intro a b ha hb
    rw [divX_add]
    exact Ideal.add_mem _ ha hb

theorem line_order_X (x : R →ₐ[K] K) (p : R[X]) (n : ℕ) :
    X * p ∈ (RingHom.ker (line x))^(n+1) ↔ p ∈ (RingHom.ker (line x))^n := by
  constructor
  · intro h
    simpa only [div_X] using line_order_div h
  intro h
  rw [pow_succ']
  exact Ideal.mul_mem_mul (line_X x) h

end
end PhaseTwo.Multiplicity
