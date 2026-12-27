import PhaseTwo.ManuscriptSpringerPresentation
import PhaseTwo.ManuscriptOppositionAll

/-!
# Corollary 10.3 for the full unipotent variety
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

open PhaseTwo.DerivedCover
variable {H : AffineGroup K B} {π : G.Hom H} [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Fact p.Prime] [CharP K p]

theorem DerivedIsogeny.geometric (h : DerivedIsogeny p π) : GeometricCover π := by
  refine ⟨h.source.group,h.target.group,h.finite,h.central,?_,?_⟩
  · intro L _ _ _
    let := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hs := h.source.group.extend L
    obtain ⟨_,_,g⟩ := ManuscriptOpposition.geometry hs (h.source.radical L)
    exact CrossSection.center_torus p hs g
  intro L _ _ _
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hs := h.target.group.extend L
  obtain ⟨_,_,g⟩ := ManuscriptOpposition.geometry hs (h.target.radical L)
  exact CrossSection.image_torus p hs g (h.image L)

theorem DerivedIsogeny.formula (h : DerivedIsogeny p π) :
    (h.geometric.cover p).Formula p := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨F,d,hb⟩ := h.simply
  have hs := h.source.group.extend L
  exact Descent.formula h.geometric (ManuscriptBound.geometry p hs d (CrossSection.self p hs F))
    (coordinates hb)

/-- Corollary 10.3, full reduced unipotent variety over any field of positive characteristic.
The right side uses group-valued natural transformations on all test algebras, with the
pointwise product. The class group on the left consists of invertible fractional ideals
modulo principal ideals. -/
theorem corollary10_3 (h : DerivedIsogeny p π) :
    ∃ (_ : IsDomain (Coord p H)),
      Nonempty (ClassGroup (Coord p H) ≃* (connected π h.finite).scheme.NaturalCharacter) :=
  h.formula.natural

/-- In characteristic two the cover, in the ground-field central-isogeny convention,
can also be supplied by the existence theorem. -/
theorem corollary10_3_two [CharP K 2] (red : H.Reductive) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.FiniteType K A)
      (G : AffineGroup K A) (ρ : G.Hom (Commutator.group red)) (_ : SchemeCover ρ)
      (h : DerivedIsogeny 2 ((Commutator.incl red).comp ρ)) (_ : IsDomain (Coord 2 H)),
        Nonempty (ClassGroup (Coord 2 H) ≃*
          (connected ((Commutator.incl red).comp ρ) h.finite).scheme.NaturalCharacter) := by
  obtain ⟨A,_,_,_,G,ρ,hρ⟩ := derived_exists_cover red
  let h := DerivedIsogeny.two red hρ
  exact ⟨A,inferInstance,inferInstance,inferInstance,G,ρ,hρ,h,corollary10_3 h⟩

end
end PhaseTwo.ManuscriptSpringer
