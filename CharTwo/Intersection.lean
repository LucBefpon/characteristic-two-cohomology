import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Finiteness.Nakayama

/-! # Artin–Rees for ideals and the separatedness of adic powers -/
namespace CharTwo
noncomputable section
open Polynomial
set_option autoImplicit false
variable {R : Type} [CommRing R]

/-- Graded ideal with nth component Iⁿ ∩ J. -/
def reesIntersection (I J : Ideal R) : Ideal (reesAlgebra I) where
  carrier := {p | ∀ n, p.val.coeff n ∈ J}
  zero_mem' n := by change (0 : R[X]).coeff n ∈ J; rw [coeff_zero]; exact J.zero_mem
  add_mem' {x y} hx hy n := by
    change (x.val + y.val).coeff n ∈ J
    rw [coeff_add]
    exact J.add_mem (hx n) (hy n)
  smul_mem' c p hp n := by
    change (c.val * p.val).coeff n ∈ J
    rw [coeff_mul]
    exact Ideal.sum_mem _ (fun i _ => J.mul_mem_left _ (hp _))

theorem reesIntersection_monomial {I J : Ideal R} {x : R} {n : ℕ}
    (h : x ∈ I ^ n) (hj : x ∈ J) :
    (⟨monomial n x, reesAlgebra.monomial_mem.mpr h⟩ : reesAlgebra I) ∈ reesIntersection I J := by
  intro i
  change (monomial n x).coeff i ∈ J
  rw [coeff_monomial, Finsupp.single_apply]
  split
  · exact hj
  · exact J.zero_mem

variable [IsNoetherianRing R]

theorem artin_rees_ideals (I J : Ideal R) :
    ∃ k : ℕ, ∀ n, I ^ n ⊓ J ≤ I ^ (n - k) * J := by
  classical
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing (reesIntersection I J)
  let k := s.sup fun p => p.val.natDegree
  refine ⟨k, fun n x hx => ?_⟩
  let p : reesAlgebra I := ⟨monomial n x, reesAlgebra.monomial_mem.mpr hx.1⟩
  have hp : p ∈ Submodule.span (reesAlgebra I) (s : Set (reesAlgebra I)) := by
    change p ∈ Ideal.span (s : Set (reesAlgebra I))
    rw [hs]
    exact reesIntersection_monomial hx.1 hx.2
  have e : ∀ c : reesAlgebra I, (c.val * p.val).coeff n ∈ I ^ (n - k) * J := by
    generalize p = q at hp ⊢
    induction hp using Submodule.span_induction with
    | mem q hq =>
      have hdeg : q.val.natDegree ≤ k := Finset.le_sup (f := fun p => p.val.natDegree) hq
      have hj : q ∈ reesIntersection I J := by rw [← hs]; exact Submodule.subset_span hq
      intro c
      rw [coeff_mul]
      apply Ideal.sum_mem
      rintro ⟨i,j⟩ hij
      have hn : i+j = n := Finset.mem_antidiagonal.mp hij
      change c.val.coeff i * q.val.coeff j ∈ _
      by_cases hj' : j ≤ k
      · exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right (by omega : n-k ≤ i)
          ((mem_reesAlgebra_iff I _).mp c.property i)) (hj j)
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.val.natDegree < j), mul_zero]
        exact Ideal.zero_mem _
    | zero => intro c; simp
    | add x y _ _ hx hy =>
      intro c
      change (c.val * (x.val + y.val)).coeff n ∈ _
      rw [mul_add, coeff_add]
      exact Ideal.add_mem _ (hx c) (hy c)
    | smul a x _ hx =>
      intro c
      change (c.val * (a.val * x.val)).coeff n ∈ _
      rw [← mul_assoc]
      exact hx (c*a)
  have h := e 1
  change ((1 : R[X]) * monomial n x).coeff n ∈ _ at h
  simpa only [one_mul, coeff_monomial, Finsupp.single_eq_same] using h

theorem krull_intersection_factor (I : Ideal R) :
    ∃ e ∈ I, ∀ x, (∀ n : ℕ, x ∈ I ^ n) → e * x = x := by
  let J := ⨅ n : ℕ, I ^ n
  obtain ⟨k, hk⟩ := artin_rees_ideals I J
  have hj : J ≤ I * J := by
    have h := hk (k + 1)
    rw [Nat.add_sub_cancel_left, pow_one] at h
    exact (le_inf (iInf_le (fun n : ℕ => I ^ n) (k+1)) le_rfl).trans h
  obtain ⟨e, he, h⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I J
    (Ideal.fg_of_isNoetherianRing _) hj
  exact ⟨e, he, fun x hx => h x (Ideal.mem_iInf.mpr hx)⟩

theorem adic_separated [IsDomain R] (I : Ideal R) (h : I ≠ ⊤)
    {x : R} (hx : ∀ n : ℕ, x ∈ I ^ n) : x = 0 := by
  obtain ⟨e, he, hf⟩ := krull_intersection_factor I
  by_contra hn
  have he' : e = 1 := mul_right_cancel₀ hn ((hf x hx).trans (one_mul x).symm)
  exact h ((I.eq_top_iff_one).mpr (he' ▸ he))

end
end CharTwo
