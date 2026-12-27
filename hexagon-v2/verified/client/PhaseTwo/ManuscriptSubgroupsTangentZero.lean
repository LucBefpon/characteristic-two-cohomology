import PhaseTwo.ManuscriptSubgroupsTangentVanish

/-! # Corollary 10.3, a sufficiently long lift kills the first derivative -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets PhaseTwo.ManuscriptBound
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] {n : ℕ}

namespace Jet
open Polynomial

theorem lose_power (p : K[X]) (m : ℕ) (h : X^(m+2) ∣ p^m) : X^2 ∣ p := by
  have hX : X ∣ p := by
    have h₁ : X ∣ p^m := (dvd_pow_self _ (by omega : m+2 ≠ 0)).trans h
    exact X_dvd_iff.mpr (eq_zero_of_pow_eq_zero (by rw [← map_pow];exact X_dvd_iff.mp h₁ :
      constantCoeff p ^ m = 0))
  obtain ⟨q,rfl⟩ := hX
  rw [pow_add,mul_pow] at h
  have hq : X^2 ∣ q^m := (mul_dvd_mul_iff_left (pow_ne_zero m X_ne_zero)).mp h
  have h₁ : X ∣ q^m := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq
  have hz : constantCoeff q ^ m = 0 := by rw [← map_pow];exact X_dvd_iff.mp h₁
  rw [sq]
  exact mul_dvd_mul_left _ (X_dvd_iff.mpr (eq_zero_of_pow_eq_zero hz))

theorem first_zero {m : ℕ} {x : Trunc K (m+2)} {y : Trunc K 2} (hx : x^m = 0)
    (hy : ∀ i, i < 2 → read K K (m+2) i x = read K K 2 i y) : y = 0 := by
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) _ x
  rw [← map_pow,cut_zero_iff] at hx
  have hp : cut K 2 p = 0 := cut_zero_iff.mpr (lose_power _ _ hx)
  apply read_ext (K := K)
  intro i hi
  rw [← hy i hi,read_cut (by omega : i < m+2),← read_cut (K := K) hi p,hp]

end Jet

end
end PhaseTwo.ManuscriptSubgroups
