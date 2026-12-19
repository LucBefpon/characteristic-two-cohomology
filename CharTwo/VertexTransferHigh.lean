import CharTwo.VertexWeightedHigh
import CharTwo.VertexTransfer
import CharTwo.VertexWeightedSystem

/-!
# Vanishing on sections from the associated graded ring

The relevant algebraic information can be supplied on the associated
graded ring for a height filtration. The internal grading is kept separate
throughout. There is no regularity, canonical-module, or Čech assumption
on the section ring.
-/

noncomputable section
namespace CharTwo.Vertex

open Regular Transfer
set_option autoImplicit false

variable {ι σ B K C : Type} [Field K] [CharP K 2] [DecidableEq ι] [Fintype ι]
    [CommRing C] [Algebra K C] {HC : ℤ → C → Prop}
    {D : Differential K (Poly ι K)}
    [Module.Finite D.H ↥(Puncture D)]
    (G : Grading (algebraMap K C) HC) (A : Split K HC (SectionHom D))

include G A in
theorem high_of_filtered_presentation [Infinite K] [Fintype σ] [Fintype B]
    {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C} (h : Quadratic D) (hn : NoNegative D)
    (P : Free.Presentation K HC d w r g) : HighColumns D := by
  obtain ⟨a,b,hp⟩ := A.presentation G (sectionGrading h hn) P
  exact high_of_presentation h hn hp

include G A in
theorem high_of_filtered_socle [IsAlgClosed K] [Nontrivial C] [Algebra.FiniteType K C]
    (h : Quadratic D) (hn : NoNegative D) (hc : Free.Connected K HC)
    (hs : Free.RegularSocle K HC) : HighColumns D := by
  obtain ⟨d,σ,B,hσ,hB,w,r,g,P⟩ := Free.presentation_of_socle G hc hs
  exact high_of_filtered_presentation G A h hn P

end CharTwo.Vertex
