import PhaseTwo.ManuscriptEmbeddingChartPair

/-!
# Detecting the coefficients of a polynomial from all constant parameters
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

open Polynomial

theorem dual_poly (f : E →ₗ[K] K) (p : Polynomial E) :
    ∃ q : Polynomial K, (∀ i, q.coeff i = f (p.coeff i)) ∧
      ∀ t, q.eval t = f (p.eval (algebraMap K E t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,hu,ha⟩ := hp
    obtain ⟨v,hv,hb⟩ := hq
    exact ⟨u+v,fun i => by rw [Polynomial.coeff_add,Polynomial.coeff_add,hu,hv,map_add],
      fun t => by rw [eval_add,eval_add,ha,hb,map_add]⟩
  | monomial n x =>
    refine ⟨Polynomial.C (f x)*Polynomial.X^n,?_,?_⟩
    · intro i
      rw [←C_mul_X_pow_eq_monomial,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
      split
      · rfl
      · rw [map_zero]
    intro t
    rw [←C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_C,eval_pow,
      eval_X,←map_pow,mul_comm x,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem coeff_in [Infinite K] {M : Submodule K E} {p : Polynomial E}
    (h : ∀ t : K, p.eval (algebraMap K E t) ∈ M) (i : ℕ) : p.coeff i ∈ M := by
  by_contra hn
  have he : M.mkQ (p.coeff i) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero M).mp hn
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K he
  obtain ⟨q,hq,hv⟩ := dual_poly (u.comp M.mkQ) p
  have hz : q = 0 := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    have ht : M.mkQ (p.eval (algebraMap K E t)) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr (h t)
    change q.eval t = eval t 0
    rw [hv,LinearMap.comp_apply,ht,map_zero,eval_zero]
  have hi := hq i
  rw [hz,Polynomial.coeff_zero,LinearMap.comp_apply,hu] at hi
  exact zero_ne_one hi

theorem ext_poly [Infinite K] {p q : Polynomial E}
    (h : ∀ t : K, p.eval (algebraMap K E t) = q.eval (algebraMap K E t)) : p = q := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (algebraMap K E).injective).mono ?_
  rintro _ ⟨t,rfl⟩
  exact h t

theorem eval_one_in {M : Submodule K E} {p : Polynomial E} (h : ∀ i, p.coeff i ∈ M) :
    p.eval 1 ∈ M := by
  rw [eval_eq_sum,sum_def]
  exact M.sum_mem fun i _ => by rw [one_pow,mul_one];exact h i

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
