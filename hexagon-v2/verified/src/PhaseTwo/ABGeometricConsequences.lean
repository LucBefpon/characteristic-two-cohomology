import PhaseTwo.ABGeometricAlgebra

/-! # Geometric-point tests for the splitting and the Levi factorization -/

namespace PhaseTwo.ABGeometric
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi PhaseTwo.ABReview

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B} {ι : L.Hom G}

/-- A multiplicative lift tested on one group of geometric points is already
the canonical splitting. In particular no bijectivity hypothesis is required. -/
theorem splitting_iff (red : G.Reductive) (f : G.FirstExt →ₐ[K] G.T) :
    ((∀ (g : G.Point (AlgebraicClosure K)) (x : AlgebraicClosure K ⊗[K] G.FirstExt),
      G.tateAction.rep.onTest _ g (f.toLinearMap.baseChange _ x) =
        f.toLinearMap.baseChange _ (G.extAction.rep.onTest _ g x)) ∧
     HasSymbol red f (AlgHom.id K G.FirstExt)) ↔ f = (splitting red).toAlgHom := by
  have sep := (G.extendField (AlgebraicClosure K)).separating_of_smooth
    (red.extendField (AlgebraicClosure K)).smooth
  exact (and_congr_left' (equivariant_iff sep _ _ _).symm).trans (ABReview.splitting_iff red f)

/-- A single geometric test on L-points enforces the Levi factorization
over the original ground field. Equivariance of the factor holds on every
test algebra over K. -/
theorem factorization (redL : L.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (f : G.FirstExt →ₐ[K] L.FirstExt)
    (h : ∀ (g : L.Point (AlgebraicClosure K)) (x : AlgebraicClosure K ⊗[K] G.FirstExt),
      L.extAction.rep.onTest _ g (f.toLinearMap.baseChange _ x) =
        f.toLinearMap.baseChange _ (G.extAction.rep.onTest _ (ι.point g) x)) :
    (∀ q, ∀ a ∈ G.FirstExtq q, f a ∈ L.FirstExtq q) ∧
    (∀ a, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ q, ∀ b ∈ L.FirstExtq q, ψ b ∈ L.FirstExtq q) ∧ f = ψ.comp ι.pullExt := by
  have sep := (L.extendField (AlgebraicClosure K)).separating_of_smooth
    (redL.extendField (AlgebraicClosure K)).smooth
  exact LeviCheck.theoremA_levi_factorization_field redL redG ι hι f
    ((over_iff sep ι _ _ _).mpr h)

end
end PhaseTwo.ABGeometric
