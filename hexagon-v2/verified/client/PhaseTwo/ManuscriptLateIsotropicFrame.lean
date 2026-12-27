import PhaseTwo.ManuscriptLateGram

/-! # Proposition 12.1, a triangular family of isotropic frames

Fix the entries on and below each diagonal pair of rows. Above them,
set the first rows equal to zero and solve the second rows successively
in reverse order. The fixed pivots are one, so no inverses are needed.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open CharTwo.ExtensionA204.ConcreteExamples Polynomial
variable {n r m : ℕ} {I H : Col n}

namespace Frame
variable (A : Letter n → Fin n → R)

def first (i j : Fin n) := if i < j then 0 else A (e i) j

def second (i j : Fin n) : R :=
  if i < j then
    ∑ k : Fin n, if _h : i < k then
      first A k i * second k j + A (f k) i * first A k j else 0
  else A (f i) j
termination_by n-i.val
decreasing_by omega

def matrix : Matrix (Letter n) (Fin n) R :=
  Matrix.of fun a j => if a = e (idx a) then first A (idx a) j else second A (idx a) j

theorem matrix_e (i j : Fin n) : matrix A (e i) j = first A i j := by
  simp [matrix,idx_e]

theorem matrix_f (i j : Fin n) : matrix A (f i) j = second A i j := by
  simp [matrix,idx_f,Ne.symm (e_ne_f i i)]

theorem allowed {a : Letter n} {j : Fin n} (h : j ≤ idx a) : matrix A a j = A a j := by
  rcases letter a with he|he
  · rw [matrix,Matrix.of_apply,ite_eq_left he,first,ite_eq_right h.not_gt,← he]
  rw [matrix,Matrix.of_apply,ite_eq_right (show a ≠ e (idx a) from
    fun h' => e_ne_f _ _ (h'.symm.trans he)),second,ite_eq_right h.not_gt,← he]

variable [CharP R 2]

theorem upper_zero (ha : ∀ i, A (e i) i = 1) (i j : Fin n) (hij : i < j) :
    ((matrix A).transpose * sympJ R n * matrix A) i j = 0 := by
  rw [form_entry,← sum_erase_add _ _ (mem_univ i)]
  simp only [matrix_e,matrix_f]
  have he : ∑ k ∈ univ.erase i,
        (first A k i * second A k j + second A k i * first A k j) = second A i j := by
    conv => rhs; rw [second,ite_eq_left hij,← sum_erase_add _ _ (mem_univ i)]
    rw [dite_eq_right (lt_irrefl i),add_zero]
    apply sum_congr rfl
    intro k hk
    rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with h|h
    · rw [dite_eq_right h.not_gt,first,ite_eq_left h,first,ite_eq_left (h.trans hij),
        zero_mul,mul_zero,zero_add]
    rw [dite_eq_left h]
    have hk' : second A k i = A (f k) i := by rw [second,ite_eq_right h.not_gt]
    rw [hk']
  rw [he,first,ite_eq_right (lt_irrefl i),ha,one_mul,first,ite_eq_left hij,
    mul_zero,add_zero,CharTwo.add_self_eq_zero]

theorem isotropic (ha : ∀ i, A (e i) i = 1) :
    (matrix A).transpose * sympJ R n * matrix A = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  rcases lt_trichotomy i j with h|rfl|h
  · exact upper_zero A ha _ _ h
  · rw [form_entry]
    exact sum_eq_zero fun k _ => by
      rw [mul_comm (matrix A (f k) _),CharTwo.add_self_eq_zero]
  have he := upper_zero A ha _ _ h
  rw [form_entry] at he ⊢
  refine Eq.trans (sum_congr rfl fun k _ => ?_) he
  ring

end Frame

end
end PhaseTwo.ManuscriptLate.Minors
