import PhaseTwo.ABCanonicalClassification

/-! # The canonical line and possible shifts in Theorem B -/

namespace PhaseTwo.ABCanonical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {D : ℕ}

/-- Connectedness of the actual derived cohomology grading. -/
theorem connected (G : AffineGroup K A) (x : G.FirstExt) (hx : x ∈ G.extGrading.space 0) :
    ∃ c : K, x = c • (1 : G.FirstExt) := by
  obtain ⟨x, rfl⟩ := G.barExt.surjective x
  obtain ⟨c, hc⟩ := G.cup_zero_scalar x ((G.barExt_degree_iff 0 _).mp hx)
  exact ⟨c, by rw [hc, map_smul, map_one]⟩

theorem theoremB_canonical [IsAlgClosed K] (red : G.Reductive)
    {F : G.Flag} (d : F.Data) : Classification G.extAction_graded d.D d.D := by
  let := (FamilyFields.firstExt_splittingDomain G red).domain
  exact classification (G.separating_of_smooth red.smooth) (connected G) (fun _ hi => G.extDegree_neg hi)
    (d.derived_module_shift red) ((d.derived_shift red).scheme red.smooth)

end
end PhaseTwo.ABCanonical
