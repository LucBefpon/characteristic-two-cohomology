import PhaseTwo.ManuscriptLinearMinimalQuadratic
import PhaseTwo.ManuscriptLatePfSparse

/-! # Sparse tests for the remaining GLₙ matrix quadrics -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

/-- Sparse length-two paths isolate an off-diagonal square entry.
A two-cycle gives precisely the two requested diagonal entries. -/
def path (K : Type) [Field K] (i k j : Fin n) : Sq n K :=
  Matrix.single i k 1 + Matrix.single k j 1

variable {i k j : Fin n}

omit [CharP K 2] in
theorem path_trace (hi : i ≠ k) (hj : j ≠ k) : ∑ a, path K i k j a a = 0 := by
  refine sum_eq_zero fun a _ => ?_
  rw [path,Matrix.add_apply,Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hi (h.1.trans h.2.symm)),
    Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hj (h.2.trans h.1.symm)),zero_add]

omit [CharP K 2] in
theorem path_square (hi : i ≠ k) (hj : j ≠ k) :
    (path K i k j)^2 = Matrix.single i j 1 + if i = j then Matrix.single k k 1 else 0 := by
  rw [sq,path,add_mul,mul_add,mul_add]
  by_cases h : i = j
  · subst j
    simp [hi,hi.symm]
  simp [hj,hi.symm,h,Ne.symm h]

theorem select_middle (hn : 3 ≤ n) (b : Fin n) (h : ¬(i = b ∧ j = b)) :
    ∃ k, i ≠ k ∧ j ≠ k ∧ (i = j → k = b) := by
  by_cases hij : i = j
  · subst j
    have hi : i ≠ b := fun e => h ⟨e,e⟩
    exact ⟨b,hi,hi,fun _ => rfl⟩
  obtain ⟨k,hi,hj⟩ := Pf.third_pair hn i j
  exact ⟨k,hi,hj,fun e => False.elim (hij e)⟩

theorem need_mat (hn : 3 ≤ n) (b : Fin n) (h : ¬(i = b ∧ j = b)) :
    equation K (.mat i j) ∉ generated K (fun q => retain b q ∧ q ≠ .mat i j) := by
  obtain ⟨k,hi,hj,hk⟩ := select_middle hn b h
  refine separate hn trivial (Y := path K i k j) (path_trace hi hj) ?_ ?_
  · rw [expr,path_square hi hj,Matrix.add_apply,Matrix.single_apply_same]
    split
    · rw [Matrix.single_apply_of_row_ne hi.symm]
      simp
    simp
  rintro t ⟨hr,ht⟩ hs
  cases t with
  | coeff _ _ _ => exact False.elim hs
  | mat u v =>
    have he : ¬(i = u ∧ j = v) := by
      rintro ⟨rfl,rfl⟩
      exact ht rfl
    rw [expr,path_square hi hj,Matrix.add_apply,Matrix.single_apply_of_ne _ _ _ _ _ he,zero_add]
    split
    · rename_i hij
      rw [hk hij,Matrix.single_apply_of_ne _ _ _ _ _ (fun hx => hr ⟨hx.1.symm,hx.2.symm⟩)]
    rfl

theorem indispensable (hn : 3 ≤ n) (b : Fin n) {q : Eqn n} (hq : retain b q) :
    equation K q ∉ generated K (fun t => retain b t ∧ t ≠ q) := by
  cases q with
  | mat i j => exact need_mat hn b hq
  | coeff s hs ht =>
    intro he
    apply necessary_scalar (K := K) (show Wanted n s from hq)
    apply Ideal.span_mono _ he
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨q,hq.2,rfl⟩

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
