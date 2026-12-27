import PhaseTwo.ManuscriptEarlyKoszulSurject
import PhaseTwo.ManuscriptEarlyKoszulResolution

/-! # The graded free resolution coming from the flag filtration -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {R : RingParts K A I} {H : ℤ → B → Prop}

namespace Filtered
variable {Dg : Filtered R B H} {m n p : ℤ} {a b : D I} {X Y Z : Slots I}
  {x y : X.idx → B} {f : Arrow R X Y} {g : X.idx → Y.idx → B}

variable [Fintype I] {r : ℕ} {U : Slots I}
  {k : Arrow R U X} {l : U.idx → X.idx → B}

variable (Dg : Filtered R B H) (hs : ∀ n, Next R n) (ε : B →+* K)
  (hε : ∀ b, ε b = 0 ↔ Dg.grading.proj 0 b = 0)

abbrev block (n : ℕ) := Dg.shifts (Dg.sequence hs n).X

abbrev step (n : ℕ) := (Dg.sequence hs n).advance (hs n)

def resolution : Resolution ε H where
  term := Dg.block hs
  start := inferInstanceAs (Unique Unit)
  weight _ := map_zero Dg.degree
  d n := (Dg.step hs n).l
  graded n := (Dg.step hs n).lift.is_graded
  exact_zero x := by
    constructor
    · intro h
      apply (Dg.step hs 0).surject x
      · change action (0 : Unit → Unit → B) B x = 0
        have hh (u : Unit → B) : action (0 : Unit → Unit → B) B u = 0 := by
          funext i;simp [action_apply]
        exact hh x
      funext i
      change Dg.grading.proj (0-Dg.degree 0) (x i) = 0
      rw [map_zero,sub_zero]
      exact (hε _).mp (h i)
    · rintro ⟨y,rfl⟩ i
      have he := congrFun ((Dg.step hs 0).top_zero y) i
      change Dg.grading.proj (0-Dg.degree 0) _ = 0 at he
      rw [map_zero,sub_zero] at he
      exact (hε _).mpr he
  exact_succ n x := by
    constructor
    · intro h
      exact (Dg.step hs (n+1)).surject x h ((Dg.sequence hs (n+1)).pos_proj_zero x)
    · rintro ⟨y,rfl⟩
      exact (Dg.step hs (n+1)).complex y

include hε in
theorem resolution_weights (n : ℕ) (i : ((Dg.resolution hs ε hε).term n).idx) :
    ∃ a : D I, 0 ≤ a ∧ size a = n ∧
      ((Dg.resolution hs ε hε).term n).wt i = Dg.degree a :=
  ⟨_,(Dg.sequence hs n).X.nn i,(Dg.sequence hs n).stage.pure i,rfl⟩

end Filtered

end
end PhaseTwo.Manuscript.Koszul
