import CharTwo.VertexStageMaps

/-!
# The direct limit in rational representations

A compatible family of maps commuting with the G-action on every
test algebra factors uniquely through local cohomology by such a map.
-/
namespace CharTwo.Canonical.Stage.Tower
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A W : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {h : Graded U X} (Y : Tower h) (L : Internal U) (hd : G.separating)
    [AddCommGroup W] [Module K W] (V : G.Representation W) {n : ℕ} {j : ℤ}

include hd in
theorem universal (f : ∀ m, Degree U m n j →ₗ[K] W)
    (hf : ∀ m, Representation.TestMap (Y.degree m n j) V (f m))
    (he : ∀ {m k} (b : m ≤ k) x, f k (degreeMap U b n j x) = f m x) :
    ∃! t : LocalCohomology U n j →ₗ[K] W,
      Representation.TestMap (Y.cohomology n j) V t ∧
      ∀ m, t.comp (degreeInclusion L m n j) = f m := by
  obtain ⟨t,ht,hu⟩ := degreeColimit L n j f he
  refine ⟨t,⟨test hd _ _ t ?_,ht⟩,fun _ e => hu _ e.2⟩
  intro g x
  obtain ⟨m,y,rfl⟩ := degreeRepresent L x
  have hv := (Representation.intertwines_points hd _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (hf m)) g y
  have hw := (Representation.intertwines_points hd _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (Y.degree_inclusion hd L m n j)) g y
  rw [hw]
  rw [←ht m] at hv
  exact hv

end
end CharTwo.Canonical.Stage.Tower
