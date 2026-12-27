import PhaseTwo.ManuscriptLinearMinimalDeterminant

/-! # The trace at size one and the trace-free matrix at size two -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

open MvPolynomial (X aeval)

theorem size_one : LinearCone.ideal K 1 = Ideal.span {X ((0,0) : Fin 1 × Fin 1)} := by
  rw [minimal_sufficient (0 : Fin 1)]
  have he : equation K (traceEq 1 le_rfl) = X ((0,0) : Fin 1 × Fin 1) := by
    rw [trace_variables,Fin.sum_univ_one]; rfl
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    cases q with
    | mat i j => exact False.elim (hq ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩)
    | coeff s hs ht =>
      have : s = 1 := by omega
      subst s
      exact Ideal.subset_span (Set.mem_singleton_iff.mpr he)
  apply Ideal.span_le.mpr
  rintro _ rfl
  rw [← he]
  exact member (retain_trace _ _)

theorem det_two [CharP R 2] (a b c : R) : (!![a,b;c,a] : Sq 2 R).det = a^2 + b*c := by
  rw [Matrix.det_fin_two,sq,sub_eq_add_neg,CharTwo.neg_eq]
  rfl

theorem square_two [CharP R 2] (a b c : R) :
    (!![a,b;c,a] : Sq 2 R)^2 = (a^2 + b*c) • (1 : Sq 2 R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq,Matrix.mul_apply,Fin.sum_univ_two,mul_comm,
      CharTwo.add_self_eq_zero,add_comm]

/-- The three coordinates of a trace-free two-by-two matrix. -/
def a₂ : Var (1 : Fin 2) := ⟨(0,0), by decide⟩
def b₂ : Var (1 : Fin 2) := ⟨(0,1), by decide⟩
def c₂ : Var (1 : Fin 2) := ⟨(1,0), by decide⟩

variable (K)
def quadratic : Free K (1 : Fin 2) := X a₂ ^2 + X b₂ * X c₂

omit [CharP K 2] in
theorem tracefree :
    (glGenMatrix K 2).map (substitute K (1 : Fin 2)).toRingHom =
      !![X a₂,X b₂;X c₂,X a₂] := by
  refine Matrix.ext fun i j => ?_
  have h₁ : univ.erase (1 : Fin 2) = {(0 : Fin 2)} := by decide
  have h : pivot (0 : Fin 2) ≠ pivot 1 := by decide
  fin_cases i <;> fin_cases j
  · exact sub_kept (K := K) (show ((0,0) : Fin 2 × Fin 2) ≠ pivot 1 by decide)
  · exact sub_kept (K := K) (show ((0,1) : Fin 2 × Fin 2) ≠ pivot 1 by decide)
  · exact sub_kept (K := K) (show ((1,0) : Fin 2 × Fin 2) ≠ pivot 1 by decide)
  change substitute K (1 : Fin 2) (X (pivot 1)) = X a₂
  rw [sub_pivot,h₁,sum_singleton,keepVar,dite_eq_left h]
  rfl

theorem reduced_mat (i j : Fin 2) :
    reducedEqn K 1 (.mat i j) = quadratic K * (1 : Sq 2 (Free K (1 : Fin 2))) i j := by
  change (substitute K (1 : Fin 2)).toRingHom (expr (glGenMatrix K 2) (.mat i j)) = _
  rw [expr_map,tracefree,expr,square_two,Matrix.smul_apply]
  rfl

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
