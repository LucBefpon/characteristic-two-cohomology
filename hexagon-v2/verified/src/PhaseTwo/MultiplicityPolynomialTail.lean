import PhaseTwo.MultiplicityLeading
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots

/-!
# Uniqueness of an eventual polynomial and vanishing of its higher differences
-/
namespace PhaseTwo.Multiplicity
noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 360000

variable {f g : Sequence} {d : ℕ} {e : ℤ}

variable {p q : ℚ[X]}

theorem polynomial_unique (hp : ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = (f n : ℚ))
    (hq : ∃ N : ℕ, ∀ n ≥ N, q.eval (n : ℚ) = (f n : ℚ)) : p = q := by
  obtain ⟨N,hN⟩ := hp
  obtain ⟨M,hM⟩ := hq
  let u : ℕ → ℚ := fun n => ↑(n + N + M)
  have hu : Function.Injective u := by
    intro n m h
    have h' : n + N + M = m + N + M := Nat.cast_injective (R := ℚ) h
    omega
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hu).mono
  rintro _ ⟨n,rfl⟩
  exact (hN (n+N+M) (by omega)).trans (hM (n+N+M) (by omega)).symm

theorem polynomial_delta_degree (hp : p.natDegree ≤ d+1) :
    (taylor 1 p - p).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub]
  rcases eq_or_lt_of_le (show p.natDegree ≤ n by omega) with rfl | h
  · rw [coeff_taylor_natDegree,coeff_natDegree,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact h),
    coeff_eq_zero_of_natDegree_lt h,sub_zero]

theorem polynomial_zero_diff (hd : p.natDegree ≤ d)
    (hp : ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = (f n : ℚ)) : Reaches f (d+1) 0 := by
  induction d generalizing p f with
  | zero =>
    obtain ⟨N,hN⟩ := hp
    refine ⟨N,fun n hn => ?_⟩
    rw [diff,diff]
    apply sub_eq_zero.mpr
    apply Int.cast_injective (α := ℚ)
    rw [← hN (n+1) (by omega),← hN n hn,eq_C_of_natDegree_le_zero hd,eval_C,eval_C]
  | succ d ih =>
    obtain ⟨N,hN⟩ := hp
    have hv : ∃ M : ℕ, ∀ n ≥ M,
        (taylor 1 p - p).eval (n : ℚ) = ((f (n+1) - f n : ℤ) : ℚ) := by
      refine ⟨N,fun n hn => ?_⟩
      rw [eval_sub,taylor_eval,Int.cast_sub,← hN (n+1) (by omega),← hN n hn,Nat.cast_add_one]
    obtain ⟨M,hM⟩ := ih (f := fun n => f (n+1) - f n) (polynomial_delta_degree hd) hv
    exact ⟨M,fun n hn => by rw [← diff_derivative]; exact hM n hn⟩

end
end PhaseTwo.Multiplicity
