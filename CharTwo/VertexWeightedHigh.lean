import CharTwo.VertexAnyHigh
import CharTwo.VertexWeighted
import CharTwo.VertexConeFinite

/-!
# High columns and weighted presentations on sections

The graded module generators and the uniform parameter degree can be
chosen independently of the square coordinates defining the cover.
-/

noncomputable section
namespace CharTwo.Vertex

open Regular Free
set_option autoImplicit false

variable {ι σ B K : Type} [Field K] [CharP K 2] [DecidableEq ι] [Fintype ι]
    {D : Differential K (Poly ι K)} [Fintype σ] [Fintype B]
    {d : ℕ} {w : B → ℕ} {r : σ → ↥(Puncture D)} {g : B → ↥(Puncture D)}

set_option maxHeartbeats 800000 in
theorem high_of_presentation [Module.Finite D.H ↥(Puncture D)]
    (h : Quadratic D) (hn : NoNegative D)
    (P : Presentation K (SectionHom D) d w r g) : HighColumns D := by
  classical
  apply high_of_primitives h
  intro p q a hq ha hz
  exact P.primitive (sectionGrading h hn) (sectionDegreeRules D)
    (fun i => positive_section_radical h hn (P.parameter i) (by exact_mod_cast P.pos)) hq ha hz

end CharTwo.Vertex
