import PhaseTwo.MultiplicityPolynomialNewton
import PhaseTwo.MultiplicityPolynomialTail

/-!
# Rational Hilbert polynomials and the normalization by the factorial
-/
namespace PhaseTwo.Multiplicity
noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 360000

variable {f g : Sequence} {d : ℕ} {e : ℤ}

/-- Characterization allowing a zero coefficient at the chosen index. -/
theorem reaches_iff_polynomial_coeff :
    Reaches f d e ↔
    ∃ p : ℚ[X], p.natDegree ≤ d ∧ (d.factorial : ℚ) * p.coeff d = (e : ℚ) ∧
      ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = (f n : ℚ) := by
  refine ⟨Reaches.polynomial_coeff,?_⟩
  rintro ⟨p,hd,hc,hp⟩
  obtain ⟨b,hb⟩ := (polynomial_zero_diff hd hp).previous
  obtain ⟨q,_,he,hq⟩ := hb.polynomial_coeff
  have hbe : b = e := by
    apply Int.cast_injective (α := ℚ)
    rw [← he,← hc,polynomial_unique hq hp]
  exact hbe ▸ hb

theorem reaches_iff_polynomial (he : 0 < e) :
    Reaches f d e ↔
    ∃ p : ℚ[X], p.natDegree = d ∧ (d.factorial : ℚ) * p.leadingCoeff = (e : ℚ) ∧
      ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = (f n : ℚ) := by
  refine ⟨fun h => h.polynomial he,?_⟩
  rintro ⟨p,hd,hc,hp⟩
  exact reaches_iff_polynomial_coeff.mpr
    ⟨p,hd.le,by rw [← hd,coeff_natDegree,hd,hc],hp⟩

theorem numerical_iff_polynomial :
    Numerical f ↔ ∃! p : ℚ[X], ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = (f n : ℚ) := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨p,_,_,hp⟩ := h.polynomial_coeff
    exact ⟨p,hp,fun _ hq => polynomial_unique hq hp⟩
  rintro ⟨p,hp,_⟩
  exact ⟨p.natDegree+1,polynomial_zero_diff le_rfl hp⟩

theorem Reaches.unique_polynomial (h : Reaches f d e) (he : 0 < e) :
    ∃! p : ℚ[X], p.natDegree = d ∧ (d.factorial : ℚ) * p.leadingCoeff = (e : ℚ) ∧
      ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = (f n : ℚ) := by
  obtain ⟨p,hd,hc,hp⟩ := h.polynomial he
  exact ⟨p,⟨hd,hc,hp⟩,fun _ hq => polynomial_unique hq.2.2 hp⟩

end
end PhaseTwo.Multiplicity
