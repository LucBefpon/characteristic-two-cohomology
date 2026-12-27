import PhaseTwo.GroundCharacterSquares
import PhaseTwo.GroundCharacterDef
import CharTwo.CharacterSeries

/-! # The character of induced sections over the split ground field -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
variable [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)
open GroundFiltration

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] in
theorem base_inter (P Q : Submodule K A) :
    (P ⊓ Q).baseChange L = P.baseChange L ⊓ Q.baseChange L := by
  rw [← original,extend_inter,original,original]

include hs in
theorem section_rank (μ b : F.P) :
    Module.finrank K ↥(induced d μ ⊓ space σ G.frobeniusTwist.leftRegular b) =
    Module.finrank L (d.schemeWeight (Induced.rep ((G.extendField L).separating_of_smooth
      (red.extendField L).smooth) d.weights μ) b) := by
  apply square_rank red d μ
  · intro f
    obtain ⟨x,hx,he⟩ := square_base hs red d μ f.val
    refine ⟨⟨x,?_⟩,he⟩
    rw [base_inter]
    exact ⟨hx,(left_iff hs red d μ b he).mpr f.property⟩
  rintro ⟨x,hx⟩
  rw [base_inter] at hx
  obtain ⟨f,hf⟩ := square_sections d μ hx.1
  exact ⟨⟨f,(left_iff hs red d μ b hf).mp hx.2⟩,hf⟩

include red in
theorem sections_finite (i : d.Λ) : Module.Finite K (induced d i.val) := by
  let := (d.ext_character (red.extendField L)).finite_sections i
  exact (induced_size red.smooth d i.val).1

def sectionChar (i : d.Λ) : AddMonoidAlgebra ℤ F.P :=
  characterOf σ G.frobeniusTwist.leftRegular (induced d i.val) (sections_finite red d i)

include hs in
theorem section_eq (i : d.Λ) :
    sectionChar (σ := σ) red d i = d.nablaChar (red.extendField L) i := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro b
  rw [sectionChar,coeff,d.nablaChar_coeff,section_rank hs red d]

end
end PhaseTwo.GroundCharacter
