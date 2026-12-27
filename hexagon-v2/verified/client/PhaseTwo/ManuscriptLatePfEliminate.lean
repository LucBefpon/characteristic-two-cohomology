import PhaseTwo.ManuscriptLatePfTrace

/-! # Corollary 12.2, replacing any chosen paired variable by the others -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable [CharP K 2]
open MvPolynomial (X aeval)
variable {a b : Fin n}

def pivot (a : Fin n) : SpVar n := .mat (e a) (f a) (ef_lt a)
abbrev Var (a : Fin n) := {i : SpVar n // i ≠ pivot a}
abbrev Free (K : Type) [Field K] (a : Fin n) := MvPolynomial (Var a) K

def traceEq (n : ℕ) (h : 1 ≤ n) : Eqn n := .coeff 1 le_rfl h

theorem pivot_inj : pivot a = pivot b ↔ a = b := by simp [pivot,e_inj,f_inj]

theorem trace_variables (h : 1 ≤ n) :
    equation K (traceEq n h) = ∑ i, X (pivot i) := by
  rw [equation,traceEq,expr,first (generic K n)]
  exact sum_congr rfl fun i _ => by simp [spGenP,pivot,ef_lt]

def keepVar (K : Type) [Field K] (a : Fin n) (i : SpVar n) : Free K a :=
  if h : i ≠ pivot a then X ⟨i,h⟩ else 0

def substitute (K : Type) [Field K] (a : Fin n) : Polys K n →ₐ[K] Free K a :=
  aeval fun i => if h : i ≠ pivot a then X ⟨i,h⟩ else
    ∑ b ∈ univ.erase a, keepVar K a (pivot b)

def inject (K : Type) [Field K] (a : Fin n) : Free K a →ₐ[K] Polys K n :=
  aeval fun i => X i.val

omit [CharP K 2] in
theorem sub_pivot (a : Fin n) :
    substitute K a (X (pivot a)) = ∑ b ∈ univ.erase a, keepVar K a (pivot b) := by
  simp [substitute]

omit [CharP K 2] in
theorem sub_kept {i : SpVar n} (h : i ≠ pivot a) :
    substitute K a (X i) = X ⟨i,h⟩ := by
  simp [substitute,h]

omit [CharP K 2] in
theorem sub_inject (x : Free K a) : substitute K a (inject K a x) = x := by
  have he : (substitute K a).comp (inject K a) = AlgHom.id K (Free K a) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,inject,MvPolynomial.aeval_X,sub_kept i.property]
    rfl
  exact DFunLike.congr_fun he x

theorem sub_trace (a : Fin n) (h : 1 ≤ n) :
    substitute K a (equation K (traceEq n h)) = 0 := by
  rw [trace_variables,← add_sum_erase _ _ (mem_univ a),map_add,sub_pivot,map_sum]
  have he (i) (hi : i ∈ univ.erase a) :
      substitute K a (X (pivot i)) = keepVar K a (pivot i) := by
    have hk : pivot i ≠ pivot a := mt pivot_inj.mp (mem_erase.mp hi).1
    rw [sub_kept hk,keepVar,dite_eq_left hk]
  rw [sum_congr rfl he,CharTwo.add_self_eq_zero]

theorem sub_retract [Algebra K R] (φ : Polys K n →ₐ[K] R)
    (h : 1 ≤ n) (ht : φ (equation K (traceEq n h)) = 0)
    (a : Fin n) (x : Polys K n) :
    φ (inject K a (substitute K a x)) = φ x := by
  have he : (φ.comp (inject K a)).comp (substitute K a) = φ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply]
    by_cases hi : i ≠ pivot a
    · rw [sub_kept hi,inject,MvPolynomial.aeval_X]
    rw [not_ne_iff.mp hi,sub_pivot,map_sum]
    have hx (j) (hj : j ∈ univ.erase a) :
        inject K a (keepVar K a (pivot j)) = X (pivot j) := by
      have hk : pivot j ≠ pivot a := mt pivot_inj.mp (mem_erase.mp hj).1
      rw [keepVar,dite_eq_left hk,inject,MvPolynomial.aeval_X]
    rw [sum_congr rfl hx]
    rw [trace_variables,← add_sum_erase _ _ (mem_univ a),map_add] at ht
    have hn := neg_eq_of_add_eq_zero_left ht
    rwa [← map_neg,CharTwo.neg_eq] at hn
  exact DFunLike.congr_fun he x

end
end PhaseTwo.ManuscriptLate.Pf
