import PhaseTwo.MultiplicityPolynomial
import PhaseTwo.MultiplicityEqual
import PhaseTwo.MultiplicityLength

/-!
# The rational polynomial of the lengths of powers of a rational point ideal
-/
namespace PhaseTwo.Multiplicity
noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 360000

variable {f g : Sequence} {d : ℕ} {e : ℤ}

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    {m : Ideal R} {b : ℕ}

theorem Rational.length_iff (hm : Rational K m) (hb : 0 < b) :
    HasMultiplicity K m d b ↔
      ∃ p : ℚ[X], p.natDegree = d ∧ (d.factorial : ℚ) * p.leadingCoeff = (b : ℚ) ∧
        ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = ((Module.length R (R ⧸ m^n)).toNat : ℚ) := by
  rw [HasMultiplicity,and_iff_right hb,
    reaches_iff_polynomial (show 0 < (b : ℤ) by omega)]
  simp only [hm.hilbert_length,Int.cast_natCast]

theorem Rational.length_polynomial (hm : Rational K m) :
    ∃! p : ℚ[X], ∃ N : ℕ, ∀ n ≥ N,
      p.eval (n : ℚ) = ((Module.length R (R ⧸ m^n)).toNat : ℚ) := by
  simpa only [hm.hilbert_length,Int.cast_natCast] using numerical_iff_polynomial.mp hm.numerical

theorem Rational.polynomial_formula (hm : Rational K m) (ht : m ≠ ⊤) {p : ℚ[X]}
    (hp : ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = ((Module.length R (R ⧸ m^n)).toNat : ℚ)) :
    HasMultiplicity K m p.natDegree (multiplicity K m) ∧
      (p.natDegree.factorial : ℚ) * p.leadingCoeff = (multiplicity K m : ℚ) := by
  obtain ⟨a,c,h⟩ := hm.hasMultiplicity ht
  obtain ⟨q,ha,hc,hq⟩ := (hm.length_iff h.1).mp h
  obtain rfl : p = q := hm.length_polynomial.unique hp hq
  rw [ha,h.value]
  exact ⟨h,hc⟩

end
end PhaseTwo.Multiplicity
