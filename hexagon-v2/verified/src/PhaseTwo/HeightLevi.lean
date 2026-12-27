import PhaseTwo.HeightLeviField
import PhaseTwo.HeightGradedInduced

/-! # Equivariant filtered restriction on Rees and associated graded rings -/

namespace PhaseTwo.HeightLevi
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open scoped TensorProduct
open HeightField
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction R} {Y : H.AlgebraAction S} {π : R →ₐ[K] S}

open HeightGraded

variable {U : Increasing K R} {V : Increasing K S}

/-- The coefficientwise map on the Rees rings is equivariant relative
to the given map of groups, on all test algebras. -/
theorem reesMap_over (hπ : Y.Over X ι π) (p : U.Preserves V π)
    {Z : G.AlgebraAction U.rees} {W : H.AlgebraAction V.rees}
    (hZ : ReesInduced U X Z) (hW : ReesInduced V Y W) : W.Over Z ι p.reesMap := by
  apply AlgebraAction.over_action.mpr
  intro u x
  apply rees_ext
  intro m
  rw [hW,p.coeff,p.coeff,hZ]
  exact AlgebraAction.over_action.mp hπ _ _

/-- The induced map on the associated graded rings is likewise a map of
rational algebra actions. The map need not be surjective. -/
theorem grMap_over (hπ : Y.Over X ι π) (p : U.Preserves V π)
    {Z : G.AlgebraAction U.Gr} {W : H.AlgebraAction V.Gr}
    (hZ : U.Induced X Z) (hW : V.Induced Y W) : W.Over Z ι p.grMap := by
  apply AlgebraAction.over_action.mpr
  intro u x
  induction x using U.induction with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom m a =>
    obtain ⟨_,he⟩ := hZ m a (ι.dual u)
    obtain ⟨_,hk⟩ := hW m ⟨_,p m a.val a.property⟩ u
    rw [p.grMap_term,hk,he,p.grMap_term]
    exact congrArg (V.term m) (Subtype.ext (AlgebraAction.over_action.mp hπ u a.val))


variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem graded (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (hπ : Y.Over X ι π) :
    ∃ (Z : G.AlgebraAction (height redG X).Gr) (W : H.AlgebraAction (height redH Y).Gr),
      (height redG X).Induced X Z ∧ (height redH Y).Induced Y W ∧
        W.Over Z ι (preserves redH redG hι hπ).grMap := by
  obtain ⟨Z,hZ⟩ := induced_exists (U := height redG X) (X := X)
    (fun m x hx u => height_stable redG X m u x hx)
  obtain ⟨W,hW⟩ := induced_exists (U := height redH Y) (X := Y)
    (fun m x hx u => height_stable redH Y m u x hx)
  exact ⟨Z,W,hZ,hW,grMap_over hπ _ hZ hW⟩

end
end PhaseTwo.HeightLevi
