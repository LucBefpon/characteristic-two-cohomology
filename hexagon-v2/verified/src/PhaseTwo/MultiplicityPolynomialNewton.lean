import PhaseTwo.MultiplicityPolynomialBasis

/-!
# Reconstructing the eventual rational polynomial by downward differences
-/
namespace PhaseTwo.Multiplicity
noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 360000

variable {f g : Sequence} {d : ℕ} {e : ℤ}

/-- The coefficient formula remains true when the last difference is zero. -/
theorem Reaches.polynomial_coeff (h : Reaches f d e) :
    ∃ p : ℚ[X], p.natDegree ≤ d ∧ (d.factorial : ℚ) * p.coeff d = (e : ℚ) ∧
      ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = (f n : ℚ) := by
  induction d generalizing e f with
  | zero =>
    obtain ⟨N,hN⟩ := h
    refine ⟨C (e : ℚ),by simp,by simp,N,fun n hn => ?_⟩
    rw [eval_C,show f n = e from hN n hn]
  | succ d ih =>
    have ht : Reaches (binomialTerm e (d+1)) (d+1) e :=
      ⟨0, fun n _ => binomialTerm_diff _ _ n⟩
    have hz := h.sub ht
    rw [sub_self] at hz
    obtain ⟨b,hb⟩ := hz.previous
    obtain ⟨p,hp,_,N,hN⟩ := ih hb
    refine ⟨p + binomialPolynomial e (d+1),
      natDegree_add_le_of_degree_le (hp.trans d.le_succ) (binomialPolynomial_degree _ _),?_,
      N,fun n hn => ?_⟩
    · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp),zero_add,
        binomialPolynomial_coeff]
    rw [eval_add,hN n hn,binomialPolynomial_eval,Int.cast_sub,sub_add_cancel]

theorem Reaches.polynomial (h : Reaches f d e) (he : 0 < e) :
    ∃ p : ℚ[X], p.natDegree = d ∧ (d.factorial : ℚ) * p.leadingCoeff = (e : ℚ) ∧
      ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = (f n : ℚ) := by
  obtain ⟨p,hp,hc,hv⟩ := h.polynomial_coeff
  have hd : p.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hp fun hz => by
    rw [hz,mul_zero] at hc
    exact (Int.cast_ne_zero.mpr he.ne' : (e : ℚ) ≠ 0) hc.symm
  refine ⟨p,hd,?_,hv⟩
  rw [leadingCoeff,hd,hc]

end
end PhaseTwo.Multiplicity
