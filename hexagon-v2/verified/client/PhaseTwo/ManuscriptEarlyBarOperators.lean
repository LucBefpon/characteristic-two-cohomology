import PhaseTwo.ManuscriptEarlyBarLength
import PhaseTwo.ManuscriptEarlyBarRules

/-! # Left multiplication on ordered words -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

def left : W →ₗ[K] Ops K n :=
  e.constr K (fun i => Finsupp.linearCombination K (raw P e i))

theorem left_basis (i : Fin n) : left P e (e i) = Finsupp.linearCombination K (raw P e i) :=
  e.constr_basis K _ i

theorem left_atom (i : Fin n) (l : List (Fin n)) :
    left P e (e i) (atom K l) = raw P e i l := by rw [left_basis,comb_atom]

theorem left_repr (x : W) (l : List (Fin n)) : left P e x (atom K l) =
    ∑ i, e.repr x i • raw P e i l := by
  conv => lhs; rw [← e.sum_repr x,map_sum,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,left_atom]

theorem left_mem (i : Fin n) (l : List (Fin n)) :
    left P e (e i) (atom K l) ∈ space K n (l.length + 1) := by
  rw [left_atom]; exact raw_mem _ _ _ _

theorem left_unsorted (x : W) {l : List (Fin n)} (hl : ¬ l.Pairwise (· < ·)) :
    left P e x (atom K l) = 0 := by
  rw [left_repr]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [raw.eq_def,ite_eq_right hl,smul_zero]

theorem prepend (i : Fin n) (l : List (Fin n)) (h : (i::l).Pairwise (· < ·)) :
    left P e (e i) (atom K l) = atom K (i::l) := by
  obtain ⟨hi,hl⟩ := List.pairwise_cons.mp h
  rw [left_atom,raw.eq_def,ite_eq_left hl]
  cases l with
  | nil => rfl
  | cons j t => dsimp only; rw [dite_eq_left (hi j List.mem_cons_self)]

theorem square_ordered (j : Fin n) (t : List (Fin n)) (h : (j::t).Pairwise (· < ·)) :
    Square P (left P e) (e j) (atom K t) := by
  unfold Square
  rw [prepend _ _ _ _ h,left_atom,raw.eq_def,ite_eq_left h]
  dsimp only
  rw [dite_eq_right (lt_irrefl j),dite_eq_left rfl,left_repr]

theorem swap_ordered (i j : Fin n) (hji : j < i) (t : List (Fin n)) (h : (j::t).Pairwise (· < ·)) :
    Swap P (left P e) (e i) (e j) (atom K t) := by
  unfold Swap
  rw [prepend _ _ _ _ h,left_atom,raw.eq_def,ite_eq_left h]
  dsimp only
  rw [dite_eq_right (not_lt_of_ge hji.le),dite_eq_right (Ne.symm hji.ne),List.length_cons,
    trim _ (raw_mem P e i t),left_atom,left_basis,left_repr]

end
end PhaseTwo.Manuscript.Bar
