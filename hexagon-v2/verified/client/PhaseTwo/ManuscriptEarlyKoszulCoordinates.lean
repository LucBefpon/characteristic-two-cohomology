import PhaseTwo.ManuscriptEarlyKoszulTag

/-! # Finite coordinate generators for a graded submodule -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]

open CharTwo AddMonoidAlgebra
variable {X : Slots I} {z w : Label I}

theorem tag_single_zero (z : Label I) (i : X.idx) :
    tag z (Pi.single i 0 : X.idx → A) = 0 := by
  rw [Pi.single_zero,tag_zero]

theorem tag_single_add (z : Label I) (i : X.idx) (u v : A) :
    tag z (Pi.single i (u+v) : X.idx → A) = tag z (Pi.single i u : X.idx → A) +
      tag z (Pi.single i v : X.idx → A) := by
  rw [Pi.single_add,tag_add]

theorem coordinate_smul (i : X.idx) (u : A) (c : K) :
    coordinate X i (c • u) = c • coordinate X i u := by
  rw [coordinate,coordinate,← tag_smul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j;rw [Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.smul_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,smul_zero]

theorem coordinate_mul (E : IndexedAlgebra K A (Label I)) (x : E.space w) (i : X.idx) (u : A) :
    E.incl w x • coordinate X i u =
      tag (w+(X.deg i,0)) (Pi.single i (x.val*u) : X.idx → A) := by
  rw [coordinate,tag_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j;rw [Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_same,smul_eq_mul]
  · rw [Pi.smul_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,smul_zero]

theorem coordinate_fg (E : IndexedAlgebra K A (Label I)) (X : Slots I) (U : Submodule K A)
    (hf : U.FG) :
    ∃ T : Submodule E.sums (Ambient A X), T.FG ∧
      ∀ i, ∀ u ∈ U, coordinate X i u ∈ T := by
  obtain ⟨s,hs⟩ := hf
  let t := Finset.univ.biUnion fun i => s.image (coordinate X i)
  let T := Submodule.span E.sums (t : Set (Ambient A X))
  refine ⟨T,⟨t,rfl⟩,?_⟩
  intro i u hu
  rw [← hs] at hu
  induction hu using Submodule.span_induction with
  | zero => rw [coordinate,tag_single_zero];exact T.zero_mem
  | add _ _ _ _ hx hy => rw [coordinate,tag_single_add];exact T.add_mem hx hy
  | smul c _ _ hx =>
    rw [coordinate_smul]
    exact (T.restrictScalars K).smul_mem _ hx
  | mem u hu =>
    exact Submodule.subset_span (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨u,hu,rfl⟩⟩)

end
end PhaseTwo.Manuscript.Koszul
