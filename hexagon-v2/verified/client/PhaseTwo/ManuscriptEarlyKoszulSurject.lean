import PhaseTwo.ManuscriptEarlyKoszulAdvance
import PhaseTwo.ManuscriptEarlyKoszulShifts

/-! # Exactness after removing the height filtration -/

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

abbrev shifts (Dg : Filtered R B H) (X : Slots I) : Shifts :=
  ⟨X.idx,fun i => Dg.degree (X.deg i)⟩

omit [Fintype I] in
theorem Lifts.is_graded (h : Dg.Lifts f g) : Shifts.Graded H (Dg.shifts X) (Dg.shifts Y) g :=
  fun i j => (h i).1.1 j trivial

variable {T : Dg.Term r} (P : Advance T)

theorem Advance.surject (x : T.X.idx → B) (h : action T.g B x = 0)
    (hz : (Dg.shifts T.X).proj Dg.grading 0 x = 0) :
    ∃ y, action P.l B y = x := by
  have hpart (p : ℤ) : ∃ y, action P.l B y = (Dg.shifts T.X).proj Dg.grading p x := by
    by_cases hp : p = 0
    · exact ⟨0,by rw [map_zero,hp,hz]⟩
    let v := (Dg.shifts T.X).proj Dg.grading p x
    obtain ⟨m,hm⟩ := Dg.bounded (X := T.X) v
    have hv : v ∈ Dg.homogeneous T.X p :=
      fun i _ => Shifts.proj_pure Dg.grading (Dg.shifts T.X) p x i
    have hd : action T.g B v = 0 := by
      unfold v
      rw [← T.lift.is_graded.projects Dg.grading,h,Shifts.proj_zero]
    obtain ⟨y,_,hy⟩ := P.onto p m v hp ⟨hv,hm⟩ hd
    exact ⟨y,hy⟩
  choose y hy using hpart
  obtain ⟨s,hs⟩ := Shifts.decompose Dg.grading (Dg.shifts T.X) x
  exact ⟨∑ i ∈ s, y i,by rw [map_sum];simpa only [hy] using hs⟩

theorem Term.weight_pos (T : Dg.Term (r+1)) (i : T.X.idx) :
    0 < (Dg.shifts T.X).wt i := by
  apply Dg.positive (T.X.nn i)
  intro hz
  have h := T.stage.pure i
  rw [hz,map_zero] at h
  omega

theorem Term.pos_proj_zero (T : Dg.Term (r+1)) (x : T.X.idx → B) :
    (Dg.shifts T.X).proj Dg.grading 0 x = 0 := by
  funext i
  exact Dg.grading.positive (sub_neg.mpr (T.weight_pos i)) (Dg.grading.homogeneous _ _)

theorem Advance.top_zero (x : P.U.idx → B) :
    (Dg.shifts T.X).proj Dg.grading 0 (action P.l B x) = 0 := by
  rw [P.lift.is_graded.projects Dg.grading]
  exact (congrArg (action P.l B) (P.term.pos_proj_zero x)).trans (map_zero _)

end Filtered

end
end PhaseTwo.Manuscript.Koszul
