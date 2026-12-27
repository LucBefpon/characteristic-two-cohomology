import CharTwo.VertexFiniteResidue

/-!
# The vertex theorem from regular parameters

This criterion uses regularity and an upper bound on the graded pieces
of the parameter quotient. Homogeneous bases and finiteness of that
quotient, as well as all Koszul and Čech calculations, are conclusions.
-/

noncomputable section
namespace CharTwo.Vertex

open Cover Regular
set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] [DecidableEq ι]
    {D : Differential K (Poly ι K)} {J : Finset ι}

/-- Square coordinates in the punctured section ring, indexed by the
chosen subset. -/
abbrev sectionCoordinates (D : Differential K (Poly ι K)) (J : Finset ι) :
    ↥J → ↥(Puncture D) := fun i => images (squareClass D) i.val

variable [Fintype ι] [Module.Finite D.H ↥(Puncture D)]

set_option maxHeartbeats 800000 in
theorem high_of_regular (h : Quadratic D) (hn : NoNegative D)
    (hr : Chain (sectionCoordinates D J) ∅)
    (ht : TopBound (sectionCoordinates D J) (SectionHom D)) : HighColumns D := by
  let := finite_residue_of_bound h ht
  obtain ⟨B,hB,⟨A⟩⟩ := residue_basis (R := ↥(Puncture D)) (K := K) (r := sectionCoordinates D J) (sectionGrading h hn) ht
  exact high_of_parameters h (parameters (images (squareClass D)) J (sectionGrading h hn)
    (fun i => (sectionDegreeRules D).coord i.val) hr A)

theorem vertex_by_regular [IsReduced ↥(Puncture D)] [Nontrivial ↥(Puncture D)]
    (h : Quadratic D) (hr : Chain (sectionCoordinates D J) ∅)
    (ht : TopBound (sectionCoordinates D J) (SectionHom D)) :
    Function.Bijective (restrict D) :=
  vertex_of_finite h (high_of_regular h (noNegative_of_finite h) hr ht)

end CharTwo.Vertex
