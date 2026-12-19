import CharTwo.VertexSymmetry
import CharTwo.VertexGorensteinEquiv
import CharTwo.VertexTransferHigh

/-!
# Graded detection and finite self-injective dimension

The same filtered presentation controls the vertex errors and the
global self-injective dimension. All ring properties below concern the
original polynomial differential cohomology ring.
-/

noncomputable section
namespace CharTwo.Vertex

open Regular Transfer
set_option autoImplicit false

variable {ι σ B K C : Type} [Field K] [CharP K 2] [DecidableEq ι] [Fintype ι]
    [CommRing C] [Algebra K C] [IsDomain C] {HC : ℤ → C → Prop}
    {D : Differential K (Poly ι K)}
    (G : Grading (algebraMap K C) HC) (A : Split K HC (SectionHom D))

include G A in
theorem ring_of_filtered_presentation [Infinite K] [Fintype σ] [Fintype B]
    [Module.Finite D.H ↥(Puncture D)] {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C}
    (h : Quadratic D) (P : Free.Presentation K HC d w r g) (hw : Free.Symmetric w) :
    HighColumns D ∧ Function.Bijective (restrict D) ∧ IsDomain D.H ∧
      Function.Injective D.eval ∧ Gorenstein D.H := by
  let := A.domain
  have hn := noNegative_of_finite h
  obtain ⟨a,b,Q⟩ := A.presentation G (sectionGrading h hn) P
  have hu := high_of_presentation h hn Q
  have he := vertex h hu hn
  let := Function.Injective.isDomain (restrict D) he.injective
  exact ⟨hu,he,inferInstance,D.eval_injective_iff.mpr inferInstance,
    gorenstein_equiv (restrictionEquiv h hu hn).toRingEquiv (Q.gorenstein (sectionGrading h hn) hw)⟩

include G A in
theorem ring_of_filtered_pairing [IsAlgClosed K] [IsDomain D.Cone] [Algebra.FiniteType K C]
    (h : Quadratic D) (hd : TwoDirections D)
    (hl : ∀ (y : ι → K) (hy : ZeroOf D y), y ≠ 0 → IsReduced (PointLocal hy))
    (hc : Free.Connected K HC) (hs : Free.RegularPairing K HC) :
    HighColumns D ∧ Function.Bijective (restrict D) ∧ IsDomain D.H ∧
      Function.Injective D.eval ∧ Gorenstein D.H := by
  obtain ⟨hf,_⟩ := sections_of_local h hd hl
  obtain ⟨d,σ,B,hσ,hB,w,r,g,P,hw⟩ := Free.symmetric_presentation G hc hs
  exact ring_of_filtered_presentation G A h P hw

end CharTwo.Vertex
