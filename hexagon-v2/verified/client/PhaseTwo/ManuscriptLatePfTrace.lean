import PhaseTwo.ManuscriptLatePfIndispensable

/-! # Corollary 12.2, deleting any one paired entry of the matrix relation -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}

variable [CharP R 2]

theorem square_alt (h : Alternating P) : Alternating (P * sympJ R n * P) := by
  constructor
  · intro i j
    rw [mul_matrix,mul_matrix]
    refine sum_congr rfl fun a _ => ?_
    rw [h.symm i (e a),h.symm i (f a),h.symm j (e a),h.symm j (f a)]
    ring
  intro i
  rw [mul_matrix]
  refine sum_eq_zero fun k _ => ?_
  rw [h.symm (f k) i,h.symm (e k) i,mul_comm (P i (f k)),CharTwo.add_self_eq_zero]

theorem paired_sum (h : Alternating P) :
    ∑ i, (P * sympJ R n * P) (e i) (f i) = scalar P 1 * scalar P 1 := by
  let g (u : Fin n × Fin n) :=
    P (e u.1) (e u.2) * P (f u.2) (f u.1) + P (e u.1) (f u.2) * P (e u.2) (f u.1) -
      P (e u.1) (f u.1) * P (e u.2) (f u.2)
  have hs : ∑ u, g u = 0 := by
    refine sum_involution (fun u _ => u.swap) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl)
    · rintro ⟨i,j⟩ _
      have he : g (i,j).swap = g (i,j) := by
        simp only [g,Prod.swap]
        rw [h.symm (e j) (e i),h.symm (f i) (f j)]
        ring
      rw [he,CharTwo.add_self_eq_zero]
    rintro ⟨i,j⟩ _ hn he
    have hh : j = i := congrArg Prod.fst he
    subst j
    exact hn (by simp [g,h.diag])
  simp only [g,sum_sub_distrib,sub_eq_zero,Fintype.sum_prod_type] at hs
  rw [first h,sum_mul]
  simp only [mul_matrix,mul_sum]
  exact hs

theorem square_vanish (h : Alternating P) (a : Fin n) (hf : scalar P 1 = 0)
    (hg : ∀ i j, i < j → ¬(i = e a ∧ j = f a) → (P * sympJ R n * P) i j = 0) :
    P * sympJ R n * P = 0 := by
  have ha := paired_sum h
  rw [hf,zero_mul,sum_eq_single_of_mem a (mem_univ _)] at ha
  · have hu (i j : Letter n) (hij : i < j) : (P * sympJ R n * P) i j = 0 := by
      by_cases he : i = e a ∧ j = f a
      · rwa [he.1,he.2]
      exact hg i j hij he
    ext i j
    rw [Matrix.zero_apply]
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact hu i j hl
    · exact (square_alt h).diag i
    rw [(square_alt h).symm,hu j i hl]
  intro b _ hb
  exact hg _ _ (ef_lt b) (fun he => hb (e_inj.mp he.1))

theorem retained_test (h : Alternating P) (v : Letter n → R) (a : Fin n) :
    (∀ q, retain a q → expr P v q = 0) ↔
      (P * sympJ R n).mulVec v = 0 ∧ P * sympJ R n * P = 0 ∧
        ∀ s, Wanted n s → scalar P s = 0 := by
  constructor
  · intro he
    have hs (s) (h : Wanted n s) : scalar P s = 0 := he (.coeff s h.bounds.1 h.bounds.2) h
    have h1 : Wanted n 1 := ⟨0,rfl,by have := a.isLt; omega⟩
    exact ⟨funext fun i => he (.vec i) trivial,
      square_vanish h a (hs 1 h1) (fun i j lt => he (.mat i j lt)),hs⟩
  rintro ⟨hv,hp,hs⟩ q hq
  cases q with
  | vec i => rw [expr,hv,Pi.zero_apply]
  | mat i j _ => rw [expr,hp,Matrix.zero_apply]
  | coeff s _ _ => exact hs s hq

theorem minimal_sufficient [CharP K 2] (a : Fin n) :
    presentation K n = ideal K (retain a) := by
  rw [sufficient]
  apply universal
  intro S _ _ _
  let := charP_of_injective_algebraMap (algebraMap K S).injective 2
  intro φ
  rw [Ideal.span_union,sup_le_iff,matrix_test,scalar_test _ _ (fun _ h => h.bounds.2),
    family_test,and_assoc,← retained_test ((generic K n).map φ) _ a]
  simp only [equation,expr_map φ (generic K n)]

end
end PhaseTwo.ManuscriptLate.Pf
