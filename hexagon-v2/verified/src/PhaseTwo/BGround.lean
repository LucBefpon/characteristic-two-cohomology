import PhaseTwo.BField
import PhaseTwo.HeightNumbers

/-!
# Ground-field part of Theorem B, with no splitting hypothesis

The numerical and canonical statements live over K. A single geometric
presentation respects both the cohomological degree and the height grading,
and intertwines the bar comparison and the splitting of Theorem A.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CohomologyHeight
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag}
    (red : G.Reductive) (d : F.Data)

structure GroundWeights (red : G.Reductive) (d : F.Data) : Prop where
  field : WeightsOverField red d
  forms : ∃ (e : extModel red d) (t : tateModel red d) (b : barModel red d),
    t.action = e.action ∧ b.action = e.action ∧
    Carries (splitGr red) e.equiv t.equiv ∧ Carries (barGr red) b.equiv e.equiv
  ext : Counts red d (H red) (Hdegree red)
  tate : Counts red d (T red) (Tdegree red)
  bar : Counts red d (BarH red) (Bdegree red)

theorem theoremB_ground : GroundWeights red d :=
  ⟨theoremB_field red d,forms_exists red d,ext_counts red d,tate_counts red d,bar_counts red d⟩

theorem theoremB_ground_exists (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] :
    ∃ (F : (G.extendField L).Flag) (d : F.Data), GroundWeights red d := by
  obtain ⟨F,d,_⟩ := theoremB_field_exists red L
  exact ⟨F,d,theoremB_ground red d⟩

end
end PhaseTwo
