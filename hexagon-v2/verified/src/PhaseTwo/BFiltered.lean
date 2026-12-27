import PhaseTwo.BOrbit
import PhaseTwo.CartanFiltered

/-!
# Rational filtrations with one factor for each Galois orbit

Each assertion applies over the original field K. The finite Galois field
describes the factors. The individual stages and quotient isomorphisms
are K-rational, including the cutoffs within each cohomological degree.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CohomologyHeight HeightField HeightGraded FrobeniusAction
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
open WeightBlock

def FilteredCoordinates (red : G.Reductive) (L : Type) [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] : Prop :=
  ∃ (E : IntermediateField K L) (hf : FiniteDimensional K E) (hg : IsGalois K E),
    letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
    letI := hf
    letI := hg
    ∃ (F : ((G.extendField E).extendField L).Flag) (d : F.Data)
      (σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist)
      (hs : UpperField.Matches F σ) (p : GroundSection.Presentations (red.extendField E) d),
      SplitWeights (red.extendField E) d σ ∧ ∃ t : Simultaneous red hs p, Filtered t

theorem theoremB_filtered (L : Type) [Field L] [Algebra K L] [CharP L 2]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] : FilteredCoordinates red L := by
  obtain ⟨E,hf,hg,F,d,σ,hs,p,h,t⟩ := theoremB_orbit_exists red L
  exact ⟨E,hf,hg,F,d,σ,hs,p,h,t,t.filtered⟩

theorem theoremB_nonsplit :
    RationalWeights red ∧ FilteredCoordinates red (AlgebraicClosure K) :=
  ⟨theoremB_orbit red,theoremB_filtered red _⟩

end
end PhaseTwo
