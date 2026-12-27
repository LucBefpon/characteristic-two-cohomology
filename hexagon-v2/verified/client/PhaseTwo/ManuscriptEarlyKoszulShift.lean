import PhaseTwo.ManuscriptEarlyKoszulSyzygy

/-! # Shifts of a graded module -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {M : Parts R B}

omit [Fintype I] in
theorem shift_cycles (hb : 0 ≤ b) :
    cycles f (M.shift b hb) a = cycles f M (a-b) := by
  ext x
  rw [cycles_iff,cycles_iff,rows_iff,rows_iff]
  have he (i : X.idx) : M.shift b hb (a-X.deg i) = M ((a-b)-X.deg i) := by
    change M ((a-X.deg i)-b) = _
    rw [sub_right_comm]
  simp only [he]

theorem shift_trivial (hb : 0 ≤ b) :
    trivialCycles f M (a-b) ≤ trivialCycles f (M.shift b hb) a := by
  apply Submodule.span_le.mpr
  rintro x (hx : Basic f M (a-b) x)
  change x ∈ trivialCycles f (M.shift b hb) a
  apply Basic.mem
  cases hx with
  | @low c u y hc hu hy =>
    refine Basic.low (b := c+b) (by rw [map_sub] at hc;rw [map_add];omega) ?_ ?_
    · rw [add_comm,← sub_sub];exact hu
    · rw [shift_cycles,add_sub_cancel_right];exact hy
  | @coeff c v y hc hv hy =>
    refine Basic.coeff (b := c+b) (by rw [map_sub] at hc;rw [map_add];omega) ?_ ?_
    · change v ∈ M (c+b-b)
      rw [add_sub_cancel_right];exact hv
    · rw [add_comm,← sub_sub];exact hy

theorem Linear.shift (h : Linear M n r) (hb : 0 ≤ b) {s : ℕ}
    (hs : size b + r ≤ s) : Linear (M.shift b hb) n s := by
  intro j hj X Y f hf a ha
  rw [shift_cycles]
  exact (h j hj f hf (a-b) (by rw [map_sub];omega)).trans (shift_trivial hb)

end
end PhaseTwo.Manuscript.Koszul
