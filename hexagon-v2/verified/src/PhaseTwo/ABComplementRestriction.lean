import PhaseTwo.ABComplementGeometric
import PhaseTwo.ABReviewFactor
import PhaseTwo.ABGeometricConsequences
import PhaseTwo.ABFamilyCompatible

/-! # Theorem A and Corollary 7.5 using the complement presentation -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}
variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees


open PhaseTwo.ABReview

/-- The full restriction square, strictness, images and factorization
over K. Only the complementary parabolic is needed geometrically. -/
theorem theoremA_levi (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : Geometric ι) :
    (∀ x, ι.pullT (splitting redG x) = splitting redL (ι.pullExt x)) ∧
    Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
    (∀ q, ∀ y ∈ L.F q, ∃ x ∈ G.F q, ι.pullT x = y) ∧
    (∀ q, (G.FirstExtq q).map ι.pullExt.toLinearMap = L.FirstExtq q ∧
      Ideal.map ι.pullT (G.F q) = L.F q) ∧
    ∀ f : G.FirstExt →ₐ[K] L.FirstExt, L.extAction.Over G.extAction ι f →
      (∀ q, ∀ a ∈ G.FirstExtq q, f a ∈ L.FirstExtq q) ∧
      (∀ a, ι.pullExt a = 0 → f a = 0) ∧
      ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
        (∀ q, ∀ b ∈ L.FirstExtq q, ψ b ∈ L.FirstExtq q) ∧ f = ψ.comp ι.pullExt :=
  PhaseTwo.theoremA_levi redL redG ι (hι.levi redL)

/-- Testing the given algebra map on geometric points of the complement
already suffices for the factorization over K. -/
theorem factorization (redL : L.Reductive) (redG : G.Reductive)
    (hι : Geometric ι)
    (f : G.FirstExt →ₐ[K] L.FirstExt)
    (h : ∀ (g : L.Point (AlgebraicClosure K)) (x : AlgebraicClosure K ⊗[K] G.FirstExt),
      L.extAction.rep.onTest _ g (f.toLinearMap.baseChange _ x) =
        f.toLinearMap.baseChange _ (G.extAction.rep.onTest _ (ι.point g) x)) :
    (∀ q, ∀ a ∈ G.FirstExtq q, f a ∈ L.FirstExtq q) ∧
    (∀ a, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ q, ∀ b ∈ L.FirstExtq q, ψ b ∈ L.FirstExtq q) ∧ f = ψ.comp ι.pullExt :=
  ABGeometric.factorization redL redG (hι.levi redL) f h

theorem tate_factor (redL : L.Reductive) (redG : G.Reductive)
    (hι : Geometric ι)
    {f : G.T →ₐ[K] L.T} (hf : L.tateAction.Over G.tateAction ι f) :
    TateGraded redL redG f ∧ Strict f ∧
    (∀ x, ι.pullT x = 0 → f x = 0) ∧
    ∃ ψ : L.T →ₐ[K] L.T, L.tateAction.Equivariant L.tateAction ψ ∧
      TateGraded redL redL ψ ∧ Strict ψ ∧ f = ψ.comp ι.pullT ∧
      ∀ χ : L.T →ₐ[K] L.T, f = χ.comp ι.pullT → χ = ψ :=
  ABReview.tate_factor redL redG (hι.levi redL) hf

theorem family {redL : L.Reductive} {redG : G.Reductive} (hι : Geometric ι)
    {k : R ⊗[K] L.FirstExt →ₐ[R] R ⊗[K] L.T}
    {f : R ⊗[K] G.FirstExt →ₐ[R] R ⊗[K] G.T}
    (hf : ABFamily.IsFamily redG f) (hk : ABFamily.IsFamily redL k)
    (z : R ⊗[K] G.FirstExt) :
    Algebra.TensorProduct.map (AlgHom.id R R) ι.pullT (f z) =
      k (Algebra.TensorProduct.map (AlgHom.id R R) ι.pullExt z) :=
  ABFamily.levi ι (hι.levi redL) hf hk z

end
end PhaseTwo.ABComplement
