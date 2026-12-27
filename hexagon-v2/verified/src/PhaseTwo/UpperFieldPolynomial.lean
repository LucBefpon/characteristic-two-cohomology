import CharTwo.LocalTorusHalf

/-! # Homogeneous components of a polynomial lift across a square-zero ideal -/

noncomputable section
namespace PhaseTwo.UpperField
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

def part (i : ℤ) : R[X] →+ R :=
  if i < 0 then 0 else (Polynomial.lcoeff R i.toNat).toAddMonoidHom

theorem part_neg {i : ℤ} (h : i < 0) (p : R[X]) : part i p = 0 := by
  rw [part,ite_eq_left h]
  rfl

theorem part_nonneg {i : ℤ} (h : 0 ≤ i) (p : R[X]) : part i p = p.coeff i.toNat := by
  rw [part,ite_eq_right (not_lt.mpr h)]
  rfl

variable [Algebra K R] [Algebra K S] (π : R →ₐ[K] S)
    (sq : ∀ x y : R, π x = 0 → π y = 0 → x * y = 0)

include sq in
theorem part_mul {i j : ℤ} {p q : R[X]}
    (hp : ∀ n : ℕ, (n:ℤ) ≠ i → π (p.coeff n) = 0)
    (hq : ∀ n : ℕ, (n:ℤ) ≠ j → π (q.coeff n) = 0) :
    part (i+j) (p*q) = part i p * part j q := by
  by_cases h : i+j < 0
  · rw [part_neg h]
    rcases le_or_gt 0 i with hi|hi
    · rw [part_neg (show j < 0 by omega),mul_zero]
    rw [part_neg hi,zero_mul]
  rw [part_nonneg (not_lt.mp h),coeff_mul]
  have hz (v : ℕ × ℕ) (hv : v ∈ Finset.antidiagonal (i+j).toNat)
      (hne : (v.1:ℤ) ≠ i) : p.coeff v.1 * q.coeff v.2 = 0 :=
    sq _ _ (hp _ hne) (hq _ (by have := Finset.mem_antidiagonal.mp hv; omega))
  rcases le_or_gt 0 i with hi|hi
  · rcases le_or_gt 0 j with hj|hj
    · rw [part_nonneg hi,part_nonneg hj]
      apply Finset.sum_eq_single_of_mem (i.toNat,j.toNat)
      · rw [Finset.mem_antidiagonal]
        dsimp
        omega
      intro v hv hne
      exact hz v hv (by
        have := Finset.mem_antidiagonal.mp hv
        intro he
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega)))
    rw [part_neg hj,mul_zero]
    exact Finset.sum_eq_zero fun v hv => hz v hv (by have := Finset.mem_antidiagonal.mp hv; omega)
  rw [part_neg hi,zero_mul]
  exact Finset.sum_eq_zero fun v hv => hz v hv (by omega)

include sq in
theorem square_polynomial (p q : R[X]) (hp : mapAlgHom π p = 0) (hq : mapAlgHom π q = 0) :
    p*q = 0 := by
  have hz (p : R[X]) (h : mapAlgHom π p = 0) (i : ℕ) : π (p.coeff i) = 0 := by
    have he := congrArg (fun z : S[X] => z.coeff i) h
    rwa [coe_mapAlgHom,coeff_map,coeff_zero] at he
  ext n
  rw [coeff_mul,coeff_zero]
  exact Finset.sum_eq_zero fun _ _ => sq _ _ (hz p hp _) (hz q hq _)

end PhaseTwo.UpperField
