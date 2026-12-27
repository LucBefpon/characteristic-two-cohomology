import PhaseTwo.LineFieldCompare

/-! # Descent of a polynomial square by its even coefficients -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharP K 2]

theorem coeff_square (p : K[X]) (n : ℕ) : (p^2).coeff (n*2) = (p.coeff n)^2 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [AffineGroup.add_sq K,coeff_add,ha,hb,coeff_add,AffineGroup.add_sq K]
  | monomial i c =>
    rw [monomial_pow,coeff_monomial,coeff_monomial]
    by_cases e : n = i
    · subst i
      simp
    have h : i * 2 ≠ n * 2 := by omega
    simp [e,h.symm]

theorem coeff_odd (p : K[X]) (n : ℕ) : (p^2).coeff (n*2+1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [AffineGroup.add_sq K,coeff_add,ha,hb,zero_add]
  | monomial i c =>
    rw [monomial_pow,coeff_monomial]
    have h : i * 2 ≠ n * 2 + 1 := by omega
    simp [h.symm]

variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem square_descends {p : K[X]} {q : L[X]} (e : q^2 = p.map (algebraMap K L)) :
    (∃ a : K[X], a^2 = p) ↔ ∀ n : ℕ, ∃ c : K, c^2 = p.coeff (n*2) := by
  constructor
  · rintro ⟨a,rfl⟩ n
    exact ⟨a.coeff n,(coeff_square a n).symm⟩
  intro h
  have hm : q ∈ (mapRingHom (algebraMap K L)).range := by
    apply (mem_map_range _).mpr
    intro n
    obtain ⟨c,hc⟩ := h n
    refine ⟨c,SquarePair.sq_injective L ?_⟩
    rw [← map_pow,hc,← coeff_square,e,coeff_map]
  obtain ⟨a,ha⟩ := hm
  change a.map (algebraMap K L) = q at ha
  refine ⟨a,Polynomial.map_injective _ (algebraMap K L).injective ?_⟩
  rw [Polynomial.map_pow,ha,e]

end
end PhaseTwo.LineField
