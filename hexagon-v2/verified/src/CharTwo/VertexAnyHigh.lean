import CharTwo.VertexAnyRegular
import CharTwo.VertexGradedQuotient
import CharTwo.VertexByRegular

/-!
# A regular-sequence criterion without a coordinate restriction

The quadratic parameters may be arbitrary homogeneous sections of degree
two. They automatically lie in the radical of the original square ideal.
The degree bound can instead be deduced from a socle bound or from a
nondegenerate multiplication pairing on the parameter quotient.
-/

noncomputable section
namespace CharTwo.Vertex

open Cover Regular
set_option autoImplicit false

variable {σ ι K : Type} [Field K] [CharP K 2] [DecidableEq ι] [Fintype ι]
    {D : Differential K (Poly ι K)} [Module.Finite D.H ↥(Puncture D)]

abbrev sectionSquareIdeal (D : Differential K (Poly ι K)) :=
  generated (images (squareClass D)) Finset.univ

theorem finite_square_quotient (h : Quadratic D) :
    Module.Finite K (↥(Puncture D) ⧸ sectionSquareIdeal D) :=
  finite_residue_of_radical h fun i =>
    Ideal.le_radical (generator_mem (images (squareClass D)) (Finset.mem_univ i))

theorem positive_section_radical (h : Quadratic D) (hn : NoNegative D)
    {x : Puncture D} {q : ℤ} (hx : SectionHom D q x) (hq : 0 < q) :
    x ∈ (sectionSquareIdeal D).radical := by
  let := finite_square_quotient h
  exact (sectionGrading h hn).positive_radical (sectionDegreeRules D).coord hx hq

variable [Fintype σ] [DecidableEq σ] {r : σ → ↥(Puncture D)}

set_option maxHeartbeats 800000 in
/-- The top bound is imposed on an ordinary finite parameter quotient.
Neither its finite-dimensionality nor any Čech exactness is assumed. -/
theorem high_of_any_regular (h : Quadratic D) (hn : NoNegative D)
    (hd : ∀ i, SectionHom D 2 (r i)) (hr : Chain r ∅) (ht : TopBound r (SectionHom D)) :
    HighColumns D := by
  let := finite_residue_of_bound h ht
  apply high_of_primitives h
  intro p q a hq ha hz
  exact Stage.primitive_of_regular (sectionGrading h hn) (sectionDegreeRules D) hd
    (fun i => positive_section_radical h hn (hd i) (by decide)) hr ht hq ha hz

theorem high_of_socle (h : Quadratic D) (hn : NoNegative D)
    (hd : ∀ i, SectionHom D 2 (r i))
    (hp : ∀ i, images (squareClass D) i ∈ (generated r Finset.univ).radical)
    (hr : Chain r ∅) (hs : SocleBound r (SectionHom D)) : HighColumns D := by
  let := finite_residue_of_radical h hp
  exact high_of_any_regular h hn hd hr ((sectionGrading h hn).top_of_socle hd hs)

theorem high_of_pairing (h : Quadratic D) (hn : NoNegative D)
    (hd : ∀ i, SectionHom D 2 (r i)) (hr : Chain r ∅)
    (hs : PerfectResidue K r (SectionHom D)) : HighColumns D :=
  high_of_any_regular h hn hd hr ((sectionGrading h hn).top_of_pairing hs)

end CharTwo.Vertex
