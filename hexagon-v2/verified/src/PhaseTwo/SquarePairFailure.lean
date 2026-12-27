import PhaseTwo.SquarePairTestFields

/-! # Explicit tests witnessing the failure of rationality in each direction -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)


theorem forward_failure [IsDomain G.Cone] (h : ¬ DerivedCover.Absolute red) :
    (∃ b : G.Involutions, ∀ z : FractionRing G.Cone,
      z^2 ≠ algebraMap G.Cone _ (forward red b)) ∧
    (¬ ∃ f, Paired red (generic K G.Cone) f) ∧
    ¬ PerfectRing (FractionRing G.Cone) 2 := by
  have hs := mt (forward_field_squares red).mp h
  push Not at hs
  obtain ⟨b,hb⟩ := hs
  refine ⟨⟨b,hb⟩,?_,?_⟩
  · rintro ⟨f,hf⟩
    exact hb _ (hf.forward_eq b).symm
  intro hp
  exact h ((forward_generic_iff red).mp (group_perfect red _))

theorem backward_failure [IsDomain G.Involutions] (h : ¬ DerivedCover.Absolute red) :
    (∃ b : G.Cone, ∀ z : FractionRing G.Involutions,
      z^2 ≠ algebraMap G.Involutions _ (backward red b)) ∧
    (¬ ∃ f, Paired red f (generic K G.Involutions)) ∧
    ¬ PerfectRing (FractionRing G.Involutions) 2 := by
  have hs := mt (backward_field_squares red).mp h
  push Not at hs
  obtain ⟨b,hb⟩ := hs
  refine ⟨⟨b,hb⟩,?_,?_⟩
  · rintro ⟨f,hf⟩
    exact hb _ (hf.backward_eq b).symm
  intro hp
  exact h ((backward_generic_iff red).mp (cone_perfect red _))

end
end PhaseTwo.SquarePair
