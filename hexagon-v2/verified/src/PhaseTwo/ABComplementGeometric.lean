import PhaseTwo.ABComplementScalarProduct

/-! # Complement presentations of arbitrary geometric Levis over the original field -/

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


/-- Existence of a parabolic presentation over the algebraic closure.
The parabolic and the cocharacter need not descend to K. -/
def Geometric (ι : L.Hom G) : Prop :=
  ∃ μ : (splitTorus (AlgebraicClosure K) 1).Hom (G.extendField (AlgebraicClosure K)),
    SchemeComplement μ (ι.scalarExtension (AlgebraicClosure K))

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem SchemeComplement.geometric (h : SchemeComplement ρ ι) : Geometric ι :=
  ⟨_,SchemeComplement.scalarExtension (AlgebraicClosure K) h⟩

theorem geometric_iff (redL : L.Reductive) (red : G.Reductive) :
    Geometric ι ↔ IsLevi (ι.scalarExtension (AlgebraicClosure K)) :=
  (levi_iff_scheme (redL.extendField _) (red.extendField _)).symm

theorem geometric_iff_points (redL : L.Reductive) (red : G.Reductive) :
    Geometric ι ↔ (ι.scalarExtension (AlgebraicClosure K)).ClosedImmersion ∧
      ∃ μ : (splitTorus (AlgebraicClosure K) 1).Hom (G.extendField (AlgebraicClosure K)),
        Factors μ (ι.scalarExtension (AlgebraicClosure K)) (AlgebraicClosure K) := by
  rw [geometric_iff redL red,levi_iff_point_factorization (redL.extendField _) (red.extendField _)]

theorem Geometric.levi (h : Geometric ι) (redL : L.Reductive) :
    IsLevi (ι.scalarExtension (AlgebraicClosure K)) := by
  obtain ⟨μ,hμ⟩ := h
  exact SchemeComplement.levi hμ (redL.extendField _)

theorem geometric_iff_torus (redL : L.Reductive) (red : G.Reductive) :
    Geometric ι ↔ ∃ (s : ℕ) (T : (G.extendField (AlgebraicClosure K)).Torus s),
      ABReview.IsCentralizer (ι.scalarExtension (AlgebraicClosure K)) (Hull.incl T.τ.range) := by
  rw [geometric_iff redL red,levi_iff_scheme_centralizer (redL.extendField _) (red.extendField _)]

end
end PhaseTwo.ABComplement
