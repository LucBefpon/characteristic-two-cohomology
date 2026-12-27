import PhaseTwo.ManuscriptEarlyKoszulReduce

/-! # Comparison maps between free resolutions -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] {H : ℤ → B → Prop}

namespace Resolution
variable {ε : B →+* K} {P Q : Resolution ε H} {n : ℕ}

abbrev freeTerm (P : Resolution ε H) (n : ℕ) := (P.term n).idx → B

structure Carries (P Q : Resolution ε H) (n : ℕ)
    (s : P.freeTerm n →ₗ[B] Q.freeTerm n) : Prop where
  graded : Shifts.Graded H (P.term n) (Q.term n) (fun i => s (Pi.single i 1))
  range (x) : ∃ y, Q.diff n y = s (P.diff n x)

variable [Algebra K B] (L : Grading (algebraMap K B) H)

include L in
theorem Carries.homogeneous {s : P.freeTerm n →ₗ[B] Q.freeTerm n} (h : Carries P Q n s)
    {p : ℤ} {x} (hx : Shifts.Pure H (P.term n) p x) : Shifts.Pure H (Q.term n) p (s x) := by
  rw [← action_vec s x]
  exact h.graded.action_pure L hx

include L in
theorem Carries.next {s : P.freeTerm n →ₗ[B] Q.freeTerm n} (h : Carries P Q n s) :
    ∃ t : P.freeTerm (n+1) →ₗ[B] Q.freeTerm (n+1), Carries P Q (n+1) t ∧
      ∀ x, Q.diff n (t x) = s (P.diff n x) := by
  choose y hy using fun i => h.range (Pi.single i 1)
  let u (i : (P.term (n+1)).idx) :=
    (Q.term (n+1)).proj L ((P.term (n+1)).wt i) (y i)
  let t := action u B
  have ht : Shifts.Graded H (P.term (n+1)) (Q.term (n+1))
      (fun i => t (Pi.single i 1)) := by
    intro i
    dsimp only
    rw [show t (Pi.single i 1) = _ from action_basis u i]
    exact Shifts.proj_pure L _ _ _
  have he (i) : Q.diff n (u i) = s (P.d n i) := by
    change action (Q.d n) B ((Q.term (n+1)).proj L _ _) = _
    rw [← (Q.graded n).projects L]
    have hh : action (Q.d n) B (y i) = s (P.d n i) := by rw [← P.column];exact hy i
    rw [hh,(h.homogeneous L (P.graded n i)).proj_eq L]
  have hs (x) : Q.diff n (t x) = s (P.diff n x) := by
    unfold t diff
    rw [action_comp]
    have hh (i) : action (Q.d n) B (u i) = (s.comp (P.diff n)) (Pi.single i 1) := by
      rw [LinearMap.comp_apply,P.column];exact he i
    simp only [hh]
    exact action_vec (s.comp (P.diff n)) x
  refine ⟨t,⟨ht,?_⟩,hs⟩
  intro x
  apply (Q.exact_succ n _).mp
  change Q.diff n (t _) = _
  rw [hs,P.complex,map_zero]

end Resolution

end
end PhaseTwo.Manuscript.Koszul
