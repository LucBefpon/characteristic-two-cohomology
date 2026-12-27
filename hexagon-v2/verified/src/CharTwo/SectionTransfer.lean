import CharTwo.SectionScaling
import CharTwo.VertexCupPresentation
import CharTwo.CascadeDirections

/-!
# The high Čech columns from the actual Cartan algebra

No input here concerns the internal grading of the section ring, an
upper vanishing bound on it, or a comparison through the vertex.
The sole commutative algebra input in the basic version is a weighted
free presentation with the numerical bound, on the Cartan algebra.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false

namespace AffineGroup.Arc
open Vertex
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  [IsDomain A] [IsReduced ↥(Puncture G.polyD)] {c : G.Arc K}
  {e : d.Expansion} {B : BigCell d.boundedWeights} {o : BigCell.Opposition e.doubled}
  (D : B.Ordinary o) (h : B.TestOrbit c) (s : G.Smooth)
  (di : c.Dilates d) (a : d.OrbitData ((G.coneAction s).stabilizer c.coneVelocity))

include D h di a in
theorem degree_deformation :
    Nonempty (Transfer.Split K d.degreePart
      (fun q (x : Untwist K ↥(Puncture G.polyD)) => SectionHom G.polyD q (Untwist.val x))) := by
  obtain ⟨X,hx⟩ := c.section_rational h.tangent s h.dense.dominant
  have p := sectionPeaks h s X hx a
  have full := sections_full D h s X hx p
  have sur := (D.section_bijective h s (square_roots K)).2
  have hn := sections_nonnegative s h.dense.dominant sur
  have hs := sections_scaled s h.dense.dominant sur h.tangent X hx di hn
  exact ⟨(hs.associated p full).split d.cartanDegreeGrading
    (sectionGrading G.model.quadratic hn).untwist⟩

include h di in
theorem sections_finite (w : d.Representative) (hex : d.Expansion) :
    Module.Finite G.polyD.H ↥(Puncture G.polyD) := by
  let : IsDomain G.polyD.Cone := Function.Injective.isDomain c.orbit.coneVelocity h.dense.dominant
  exact (Vertex.sections_finite G.model.quadratic (di.scales.directions w hex h.tangent)).1

include D h di a in
theorem high_of_cartan_presentation (w : d.Representative)
    {σ M : Type} [Fintype σ] [Fintype M] {n : ℕ} {v : M → ℕ}
    {r : σ → d.Cartan} {g : M → d.Cartan}
    (P : Free.Presentation K d.degreePart n v r g) : SectionHigh G.polyD := by
  let := sections_finite h di w e
  obtain ⟨T⟩ := degree_deformation D h s di a
  have hn := sections_nonnegative s h.dense.dominant (D.section_bijective h s (square_roots K)).2
  obtain ⟨x,y,Q⟩ := T.presentation d.cartanDegreeGrading (sectionGrading G.model.quadratic hn).untwist P
  exact high_iff_sectionHigh.mp (high_of_presentation G.model.quadratic hn Q.original)

end AffineGroup.Arc
end
end CharTwo
