import PhaseTwo.Splitting
import PhaseTwo.ClausesCentral
import PhaseTwo.ClausesRegular
import LeviCheck.Consequences

/-!
# Theorems A and B and Corollary 7.5

The splitting in each assertion is the unique one lifting the prescribed
cohomological symbols. Theorem A and the Levi factorization use the
arbitrary ground field. The untwisted statements in B have the geometric
field of the manuscript.
-/
namespace PhaseTwo
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.Extension.ConstantRees
open PhaseTwo.Clauses
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- Evaluation, symbols, intrinsic order, splitting, and the ring assertions.
The test universe for tight closure is arbitrary. -/
theorem theoremA (red : G.Reductive) :
    Rev59.Release.EvaluationBase G red.smooth ∧
    (∀ q, ∀ x : G.T, x ∈ G.F q ↔ G.evalT x ∈ (Highest.involutionMaximal G) ^ q) ∧
    (∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ) ∧
    TightRegular.{u} G.FirstExt ∧ TightRegular.{u} G.T := by
  obtain ⟨he, ho⟩ := Rev59.Release.theoremA_core_arbitrary_field red
  exact ⟨he, ho, theoremA_splitting red, theoremA_tightRegular red⟩

/-- The compatibility square uses the original isogeny over K. -/
theorem theoremA_central (redL : L.Reductive) (redG : G.Reductive)
    (π : L.Hom G) (hπ : CentralIsogeny π) (x : G.FirstExt) :
    π.pullT (splitting redG x) = splitting redL (π.pullExt x) :=
  Rev59.Release.theoremA_central_isogeny redL redG
    (centralIsogeny_scalarExtension (AlgebraicClosure K) hπ)
    (splitting_spec redL) (splitting_spec redG) x

/-- Tate restriction and cohomological restriction agree through the splitting. -/
theorem splitting_levi (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (x : G.FirstExt) :
    ι.pullT (splitting redG x) = splitting redL (ι.pullExt x) :=
  Rev59.Overlay.theoremA_levi_splitting_compat_field redL redG ι hι
    (splitting_spec redL) (splitting_spec redG) x

/-- Compatibility, surjectivity, strictness, and the factorization in
Corollary 7.5 for every geometric Levi inclusion over K. -/
theorem theoremA_levi (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) :
    (∀ x, ι.pullT (splitting redG x) = splitting redL (ι.pullExt x)) ∧
    Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
    (∀ q, ∀ y ∈ L.F q, ∃ x ∈ G.F q, ι.pullT x = y) ∧
    (∀ q, (G.FirstExtq q).map ι.pullExt.toLinearMap = L.FirstExtq q ∧
      Ideal.map ι.pullT (G.F q) = L.F q) ∧
    ∀ f : G.FirstExt →ₐ[K] L.FirstExt, L.extAction.Over G.extAction ι f →
      (∀ q, ∀ a ∈ G.FirstExtq q, f a ∈ L.FirstExtq q) ∧
      (∀ a, ι.pullExt a = 0 → f a = 0) ∧
      ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
        (∀ q, ∀ b ∈ L.FirstExtq q, ψ b ∈ L.FirstExtq q) ∧ f = ψ.comp ι.pullExt := by
  obtain ⟨he, ht, hf⟩ := LeviCheck.theoremA_levi_surjective_field redL redG ι hι
  exact ⟨splitting_levi redL redG ι hι, he, ht, hf,
    LeviCheck.theoremA_levi_images_field redL redG ι hι,
    LeviCheck.theoremA_levi_factorization_field redL redG ι hι⟩

/-- The two untwisted algebras with the full weight, degree, character and
canonical-module assertions, together with both rational Levi filtrations.
The ambient and Levi flags need no compatibility assumption. -/
theorem theoremB [IsAlgClosed K] (redG : G.Reductive) {F : G.Flag} (d : F.Data) :
    Rev59.Release.WeightsPackage redG d ∧
    ∀ {C : Type} [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
      {J : AffineGroup K C} (redJ : J.Reductive) (ι : J.Hom G), IsLevi ι →
      ∀ {FJ : J.Flag} (dJ : FJ.Data),
      LeviCheck.RationalRestriction dJ (J.separating_of_smooth redJ.smooth)
        ((G.extUntwist redG.smooth).alongHom ι) (J.extUntwist redJ.smooth)
        (Untwist.extend ι.pullExt) ∧
      LeviCheck.RationalRestriction dJ (J.separating_of_smooth redJ.smooth)
        ((G.tateUntwist redG.smooth).alongHom ι) (J.tateUntwist redJ.smooth)
        (Untwist.extend ι.pullT) := by
  refine ⟨Rev59.Release.theoremB_core_algClosed redG d, ?_⟩
  intro C _ _ _ J redJ ι hι FJ dJ
  exact LeviCheck.theoremB_levi_rational redJ redG ι hι dJ

end
end PhaseTwo
