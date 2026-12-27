import PhaseTwo.ManuscriptLateIsotropicFrame
import PhaseTwo.ManuscriptLateInitial

/-! # Proposition 12.1, a weight on the entries of an isotropic frame

Rescaling whole columns preserves isotropy. Every entry that was solved
for lies strictly above the weight bound. On and below the diagonal
pairs the indicated coefficient is the chosen free entry.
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

def weight (a : Letter n) (j : Fin n) := (n-j.val)*a.val

namespace Frame
variable (u : Letter n → Fin n → R)

def free (a : Letter n) (j : Fin n) : Polynomial R :=
  X^(weight a j - weight (e j) j) * C (u a j)

def weighted : Matrix (Letter n) (Fin n) (Polynomial R) :=
  matrix (free u) * Matrix.diagonal (fun j => X^(weight (e j) j))

theorem free_pivot (h : ∀ i, u (e i) i = 1) (i : Fin n) : free u (e i) i = 1 := by
  simp [free,h]

theorem weighted_isotropic [CharP R 2] (h : ∀ i, u (e i) i = 1) :
    (weighted u).transpose * sympJ (Polynomial R) n * weighted u = 0 := by
  let Y := matrix (free u)
  let D : Matrix (Fin n) (Fin n) (Polynomial R) :=
    Matrix.diagonal (fun j => X^(weight (e j) j))
  change (Y*D).transpose * _ * (Y*D) = 0
  have hh : Y.transpose * sympJ (Polynomial R) n * Y = 0 :=
    isotropic _ (free_pivot u h)
  rw [Matrix.transpose_mul,Matrix.mul_assoc D.transpose,Matrix.mul_assoc D.transpose,
    ← Matrix.mul_assoc _ Y D,hh,Matrix.zero_mul,Matrix.mul_zero]

def leading (a : Letter n) (j : Fin n) := if j ≤ idx a then u a j else 0

theorem entry (a : Letter n) (j : Fin n) :
    Initial (weighted u a j) (weight a j) (leading u a j) := by
  rw [weighted,Matrix.mul_diagonal,leading]
  split
  next h =>
    have he : weight (e j) j ≤ weight a j := by
      apply Nat.mul_le_mul_left
      simp only [idx,Fin.le_def] at h
      simp only [e]
      omega
    rw [allowed _ h,free,mul_right_comm,← pow_add,Nat.sub_add_cancel he]
    exact Initial.pure _ _
  next h =>
    have he : weight a j < weight (e j) j := by
      apply Nat.mul_lt_mul_of_pos_left _ (by omega)
      simp only [idx,Fin.le_def] at h
      simp only [e]
      omega
    rw [mul_comm]
    exact Initial.larger _ he

end Frame

end
end PhaseTwo.ManuscriptLate.Minors
