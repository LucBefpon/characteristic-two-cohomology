import PhaseTwo.ManuscriptEarlySpecialFlag
import PhaseTwo.ManuscriptEarlySpecialConjugation

/-! # The elementary positive roots and their tangent vectors -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n] {i j a b : I n}

open Polynomial

def parameter (h : i ≠ j) : (flag K n).Parameter (letter i - letter j) where
  u := trans K h
  zero := trans_zero K h
  add := trans_add K h
  regular := trans_regular K h
  scales := diagonal_scaling K h

theorem parameter_matrix (h : i ≠ j) :
    tangent K n (parameter K h).vector = Matrix.single i j 1 := by
  ext a b
  let q := parameter K h
  have hp : q.path.eval (entry K n a b) = C ((1 : MatrixN n K) a b) +
      if i = a ∧ j = b then X else 0 := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval,q.path_at]
    change (trans K h t).eval (entry K n a b) = _
    rw [trans,points_symm_eval,transvec_apply,eval_add,eval_C,Matrix.one_apply]
    by_cases h' : i = a ∧ j = b <;> simp [h']
  rw [tangent_apply,Parameter.vector_apply,show parameter K h = q from rfl,hp,coeff_add,
    coeff_C,ite_eq_right one_ne_zero,zero_add,Matrix.single_apply]
  split <;> simp

theorem positive (h : i < j) : letter i - letter j ∈ (data K n).roots := by
  apply ((data K n).positive _).mpr
  let p := parameter K h.ne
  have hn : p.vector ≠ 0 := by
    intro he
    have hm := parameter_matrix K h.ne
    change tangent K n p.vector = _ at hm
    rw [he,map_zero] at hm
    exact (zero_ne_one : (0:K) ≠ 1) (by simpa using congrArg (fun z : MatrixN n K => z i j) hm)
  exact ⟨sub_ne_zero.mpr (fun e => h.ne (letter_injective e)),p.vector,
    p.vector_in (fun x => (standard K n).upper h x),hn,p.vector_weight⟩

end
end PhaseTwo.Manuscript.Special
