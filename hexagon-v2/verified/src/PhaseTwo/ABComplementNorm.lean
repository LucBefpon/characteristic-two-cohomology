import PhaseTwo.ABReviewLevi

/-! # Coprime averaging in a solvable group, one derived layer -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement

variable {P : Type} [Group P] {U : Subgroup P} {x y : P} {n : ℕ}

/-- An odd power can be inverted on any element of 2-power order. -/
theorem invert_odd {a : P} {k : ℕ} (ha : a^(2^k : ℕ) = 1) (hn : Odd n) :
    ∃ m : ℤ, (a^n)^m = a := by
  have hc : n.Coprime (2^k) := (Nat.coprime_two_left.mpr hn).symm.pow_right k
  have he := Nat.gcd_eq_gcd_ab n (2^k)
  rw [hc.gcd_eq_one] at he
  have hu := congrArg (fun i : ℤ => a ^ i) he
  rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, ha,
    one_zpow, mul_one, pow_one] at hu
  exact ⟨_, hu.symm⟩

/-- Multiply the partial products of a cyclic cocycle in the abelianization. -/
theorem partial_product (φ : P →* P) (a : P) (d : ℕ → P) (hd : d 0 = 1)
    (hs : ∀ k, d (k+1) = φ (d k) * a) (n : ℕ) :
    ∃ v : P, Group.Abelianization.of (φ v) * Group.Abelianization.of a ^ n =
      Group.Abelianization.of v * Group.Abelianization.of (d n) := by
  induction n with
  | zero => exact ⟨1, by rw [hd, map_one, map_one, pow_zero]⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v * d n, ?_⟩
    rw [hs, map_mul, map_mul, map_mul, map_mul, pow_succ]
    calc
      _ = (Group.Abelianization.of (φ v) * Group.Abelianization.of a ^ n) *
          (Group.Abelianization.of (φ (d n)) * Group.Abelianization.of a) := by ac_rfl
      _ = _ := by rw [hv]

theorem cyclic_step (φ : P →* P) (a : P) (d : ℕ → P) (hd : d 0 = 1)
    (hs : ∀ k, d (k+1) = φ (d k) * a) (hn : Odd n) (hc : d n = 1)
    (ha : ∃ k : ℕ, a^(2^k : ℕ) = 1) :
    ∃ u : P, u⁻¹ * φ u * a ∈ commutator P := by
  obtain ⟨v, hv⟩ := partial_product φ a d hd hs n
  rw [hc, map_one, mul_one] at hv
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := invert_odd hk hn
  have he := congrArg (fun x => x ^ m) hv
  rw [mul_zpow, ← map_pow, ← map_zpow _ (a^n), hm] at he
  refine ⟨v ^ m, ?_⟩
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    map_zpow, map_zpow, map_zpow, mul_assoc, he, inv_mul_cancel]

end
end PhaseTwo.ABComplement
