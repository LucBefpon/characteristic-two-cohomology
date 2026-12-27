import PhaseTwo.ManuscriptChowCycles

/-!
# Discarding components disjoint from a fiber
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
variable [Algebra F A] [Algebra F[X] A] [IsScalarTower F F[X] A]

def near (d : A) : Ideal A where
  carrier := {x | ∃ z : A, x = d*z*x}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨u,h⟩ ⟨v,g⟩
    refine ⟨u + v - d*u*v,?_⟩
    linear_combination (1 - d*v)*h + (1 - d*u)*g
  smul_mem' := by
    rintro a b ⟨u,h⟩
    refine ⟨u,?_⟩
    change a*b = d*u*(a*b)
    rw [mul_left_comm,← h]

theorem near_dvd {x d : A} (h : x ∈ near d) : d ∣ x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z*x,hz.trans (mul_assoc _ _ _)⟩

theorem near_cancel {d : A} (hr : ∀ x, d*x = 0 → x = 0)
    {x : A} (n : ℕ) (h : d^n*x ∈ near d) : x ∈ near d := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    obtain ⟨z,hz⟩ := h
    apply ih
    refine ⟨z,sub_eq_zero.mp (hr _ ?_)⟩
    rw [mul_sub,mul_left_comm d (d*z),← hz,sub_self]

theorem near_poly {d : A} {c : F}
    (hd : algebraMap F[X] A (X - C c) = d)
    (hr : ∀ x, d*x = 0 → x = 0)
    {p : F[X]} (hp : p ≠ 0) {x : A} (hx : algebraMap F[X] A p * x ∈ near d) :
    x ∈ near d := by
  obtain ⟨q,hq,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  rw [hq,map_mul,map_pow,hd,mul_assoc] at hx
  obtain ⟨z,hz⟩ := near_cancel hr _ hx
  let m := algebraMap F A
  let u := q.eval c
  have hu : u ≠ 0 := fun h => hn (dvd_iff_isRoot.mpr h)
  have hh : d ∣ algebraMap F[X] A q - m u := by
    have h := map_dvd (algebraMap F[X] A) (show X - C c ∣ q - C u from X_sub_C_dvd_sub_C_eval)
    rw [hd,map_sub] at h
    rwa [show m u = algebraMap F[X] A (C u) from IsScalarTower.algebraMap_apply F F[X] A u]
  obtain ⟨w,hw⟩ := hh
  refine ⟨m u⁻¹ * (z * algebraMap F[X] A q - w),?_⟩
  have hv : m u⁻¹ * m u = 1 := by rw [← map_mul,inv_mul_cancel₀ hu,map_one]
  linear_combination -x * hv - m u⁻¹ * x * hw + m u⁻¹ * hz

end
end PhaseTwo.ManuscriptChow
