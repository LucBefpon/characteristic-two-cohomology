import PhaseTwo.ManuscriptEarlyKoszulPresentation
import PhaseTwo.ManuscriptEarlyKoszulMinimal

/-! # The positive ideal and the next relation space -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable (M : Parts R B)

/-- A submodule obtained by retaining a subset of the degrees. -/
def restrict (P : D I → Prop) (hP : ∀ a b, 0 ≤ b → P a → P (b+a)) : Parts R B where
  part a := if P a then M a else ⊥
  pos {a y} hy hn := by
    split at hy
    · exact M.pos hy hn
    · rw [Submodule.mem_bot] at hy
      exact (hn hy).elim
  mul {a b u v} hu hv := by
    by_cases hz : u = 0
    · rw [hz,zero_smul];exact Submodule.zero_mem _
    split at hv
    · next h =>
      rw [ite_eq_left (hP b a (R.pos hu hz) h)]
      exact M.mul hu hv
    · rw [Submodule.mem_bot] at hv
      rw [hv,smul_zero];exact Submodule.zero_mem _
  finite a := by
    by_cases h : P a
    · rw [ite_eq_left h];exact M.finite _
    · rw [ite_eq_right h];exact Module.Finite.iff_fg.mpr Submodule.fg_bot

def cut (M : Parts R B) (n : ℕ) : Parts R B :=
  restrict M (fun a => (n:ℤ) < size a)
    (fun _ _ h h' => by rw [map_add];have := size_nonneg h;omega)

variable {M} {x : B}

omit [IsScalarTower K A B] in
theorem cut_eq (h : (n:ℤ) < size a) : cut M n a = M a := ite_eq_left h

omit [IsScalarTower K A B] in
theorem cut_le (M : Parts R B) (n : ℕ) (a : D I) : cut M n a ≤ M a := by
  by_cases h : (n:ℤ) < size a
  · rw [cut_eq h]
  · rw [show cut M n a = ⊥ from ite_eq_right h];exact bot_le

omit [IsScalarTower K A B] in
theorem cut_pos (hx : x ∈ cut M n a) (hn : x ≠ 0) : (n:ℤ) < size a := by
  by_contra h
  have he : cut M n a = ⊥ := ite_eq_right h
  rw [he,Submodule.mem_bot] at hx
  exact hn hx

theorem cut_cycles (h : X.Pure n) (ha : (n:ℤ) < size a) :
    cycles f (cut R.reg 0) a = cycles f R.reg a := by
  ext x
  rw [cycles_iff,cycles_iff,rows_iff,rows_iff]
  have he (i : X.idx) : cut R.reg 0 (a-X.deg i) = R.reg (a-X.deg i) :=
    cut_eq (by rw [map_sub,h i];omega)
  simp only [he]

end
end PhaseTwo.Manuscript.Koszul
