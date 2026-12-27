import PhaseTwo.CartanCohomology
import PhaseTwo.BSplit

/-!
# Theorem B over arbitrary fields, indexed by rational summands

The finite Galois extension is constructed inside the given algebraic
closure. The ground summands have a separate intrinsic definition by
the original group action and the height grading.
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

def OrbitCoordinates (red : G.Reductive) (L : Type) [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] : Prop :=
  ∃ (E : IntermediateField K L) (hf : FiniteDimensional K E) (hg : IsGalois K E),
    letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
    letI := hf
    letI := hg
    ∃ (F : ((G.extendField E).extendField L).Flag) (d : F.Data)
      (σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist)
      (hs : UpperField.Matches F σ) (p : GroundSection.Presentations (red.extendField E) d),
      SplitWeights (red.extendField E) d σ ∧ Simultaneous red hs p

theorem theoremB_orbit_exists (L : Type) [Field L] [Algebra K L] [CharP L 2]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] : OrbitCoordinates red L := by
  obtain ⟨E,hf,hg,F,d,σ,h⟩ := theoremB_galois (L := L) red
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  obtain ⟨p⟩ := h.sections
  exact ⟨E,hf,hg,F,d,σ,h.chart,p,h,simultaneous red p h.chart⟩

structure RationalWeights (red : G.Reductive) : Prop where
  geometric : ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (F : (G.extendField L).Flag) (d : F.Data), GroundWeights red d
  coordinates : ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L], OrbitCoordinates red L
  ext : WeightBlock.Canonical (extActions red).gr (H red).grade (Hdegree red)
  tate : WeightBlock.Canonical (tateActions red).gr (T red).grade (Tdegree red)
  bar : WeightBlock.Canonical (barActions red).gr (BarH red).grade (Bdegree red)

theorem theoremB_orbit : RationalWeights red := by
  obtain ⟨E,hf,hg,F,d,σ,hs,p,_,h⟩ := theoremB_orbit_exists red (AlgebraicClosure K)
  exact ⟨fun _ _ _ _ _ _ d => theoremB_ground red d,theoremB_orbit_exists red,
    h.ext.canonical,h.tate.canonical,h.bar.canonical⟩

end
end PhaseTwo
