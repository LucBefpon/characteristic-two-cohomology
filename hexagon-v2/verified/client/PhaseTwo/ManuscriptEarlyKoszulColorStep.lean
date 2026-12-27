import PhaseTwo.ManuscriptEarlyKoszulUnion
import PhaseTwo.ManuscriptEarlyKoszulColors

/-! # The coordinate-ideal step for a linear resolution -/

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

theorem colors_linear (M : Parts R B) (N : I → Parts R B)
    (he : ∀ i, colors M {i} = (N i).shift (atom i) (atom_nonneg i))
    (hl : ∀ i, Linear (N i) n 0)
    (hr : ∀ j < n, ∀ i S, Linear (colors (N i) S) j 1)
    (S : Finset I) : Linear (colors M S) n 1 := by
  induction S using Finset.induction_on with
  | empty =>
    intro j _ X Y f _ a _ x hx
    have hz : x = 0 := by
      funext i
      have hm := (rows_iff.mp (cycles_iff.mp hx).1) i
      rw [colors_apply,ite_eq_right (show ¬ Hit ∅ _ by simp [Hit]),Submodule.mem_bot] at hm
      exact hm
    rw [hz]
    exact Submodule.zero_mem _
  | @insert i S hi ih =>
    have h : Linear (colors M {i}) n 1 := by
      rw [he]
      exact (hl i).shift _ (by rw [size_atom];simp)
    refine union_linear h ih ?_ (colors_insert M i S) (colors_inter M i S)
    intro j hj
    rw [he,colors_shift _ hi]
    exact (hr j hj i S).shift _ (by rw [size_atom];simp)

end
end PhaseTwo.Manuscript.Koszul
