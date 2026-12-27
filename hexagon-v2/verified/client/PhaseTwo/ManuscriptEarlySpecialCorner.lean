import PhaseTwo.ManuscriptEarlySpecialGeneration

/-! # The lower-left corner and its square-zero witness -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

/-- The first and last two indices, labeled in increasing order. -/
structure Corner (n : ℕ) where
  a : I n
  b : I n
  i : I n
  j : I n
  ab : a < b
  bi : b < i
  ij : i < j
  left : ∀ k, k ≤ b → k = a ∨ k = b
  right : ∀ k, i ≤ k → k = i ∨ k = j

def corner (h : 3 ≤ n) : Corner n where
  a := ⟨0,by omega⟩
  b := ⟨1,by omega⟩
  i := ⟨n-1,by omega⟩
  j := Fin.last n
  ab := by simp [Fin.lt_def]
  bi := by simp only [Fin.lt_def];omega
  ij := by simp only [Fin.lt_def,Fin.val_last];omega
  left := by intro k h; simp only [Fin.le_def,Fin.ext_iff] at h ⊢;omega
  right := by intro k h; simp only [Fin.le_def,Fin.ext_iff,Fin.val_last] at h ⊢;omega

namespace Corner
variable (K) (c : Corner n)

theorem ai : c.a < c.i := c.ab.trans c.bi
theorem bj : c.b < c.j := c.bi.trans c.ij
theorem aj : c.a < c.j := c.ai.trans c.ij

def witness : MatrixN n K := Matrix.single c.i c.a 1 + Matrix.single c.j c.b 1

theorem witness_square : c.witness K * c.witness K = 0 := by
  rw [witness,add_mul,mul_add,mul_add]
  simp only [single_mul_single,ite_eq_right c.ai.ne,ite_eq_right c.aj.ne,
    ite_eq_right c.bi.ne,ite_eq_right c.bj.ne,add_zero]
end Corner

end
end PhaseTwo.Manuscript.Special
