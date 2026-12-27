import PhaseTwo.ManuscriptSquaresPath
import PhaseTwo.ManuscriptSquaresAlternating

/-!
# The simple groups in the sentence following Corollary 10.5
-/
namespace PhaseTwo.ManuscriptSquares.Simple
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction CharTwo.PhaseTwo.AC
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.DegreeTable
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Trace
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 170000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : ℕ}

/-- Even positive rank in type A, with no restriction on the central lattice. -/
def EvenA (d : F.Data) : Prop :=
  ∃ j : ℕ, 0 < j ∧ Nonempty (HasType d (typeA (2*j)))

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem index (hs : Semisimple G) (hi : IrreducibleDiagram d) :
    d.f = 0 ↔ EvenA d := by
  constructor
  · intro hf
    obtain ⟨n,hn,⟨ht⟩⟩ := diagram hs.reductive hi hf
    obtain ⟨j,hj⟩ := even_A hs ht hf
    exact ⟨j,by omega,by rw [show 2*j = n by omega]; exact ⟨ht⟩⟩
  rintro ⟨j,_,⟨ht⟩⟩
  exact zero_of_even hs.reductive ht

theorem simple_groups (hs : Semisimple G) (hi : IrreducibleDiagram d) :
    (Lie hs.reductive ↔ EvenA d) ∧ (Group hs.reductive ↔ EvenA d) ∧
      (ManuscriptCentral.AllSmooth G ↔ EvenA d) := by
  obtain ⟨hl,hg,hf⟩ := corollary10_5 hs.reductive d
  have h := hf.symm.trans (index hs hi)
  exact ⟨hl.trans h,hg.trans h,h⟩

end
end PhaseTwo.ManuscriptSquares.Simple
