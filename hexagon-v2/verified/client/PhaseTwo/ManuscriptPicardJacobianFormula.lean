import PhaseTwo.ManuscriptPicardJacobianCodim
import PhaseTwo.ManuscriptPicardFlagRegular

/-!
# Picard groups from the differential rank test

Use the ordinary character equations. One only needs a family of
generators with independent differentials off codimension two.
All tests of differential rank are on the geometric field.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L E A B C R T : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

/-- Numerical test on the full character fibre. -/
def CharacterRank (G : AffineGroup K A) : Prop :=
  ∃ (r : ℕ) (χ : Fin r → A), Ideal.span (Set.range χ) = traceIdeal G ∧
    Depth.RankCondition K χ

/-- The same argument applies to a subfamily known to cut out the
correct set of closed points, without generation of the trace ideal. -/
def EquationRank (p : ℕ) (G : AffineGroup K A) : Prop :=
  ∃ (r : ℕ) (χ : Fin r → A), Equations p G (Ideal.span (Set.range χ)) ∧
    Depth.RankCondition K χ

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]

theorem CharacterRank.equations (p : ℕ) [Fact p.Prime] [CharP K p] (d : CharacterRank G) :
    EquationRank p G := by
  obtain ⟨r,χ,he,hd⟩ := d
  exact ⟨r,χ,by rw [he]; exact trace_equations _ _,hd⟩

theorem EquationRank.cut [IsAlgClosed K] [IsDomain (Coord p G)]
    (d : EquationRank p G) (hs : G.Smooth) : TraceCut p G ∧ IsIntegrallyClosed (Coord p G) := by
  obtain ⟨r,χ,e,h⟩ := d
  obtain ⟨_,hn⟩ := h.normal hs e
  have he : Ideal.span (Set.range χ) = ideal p G := by
    rw [← e.radical]
    apply le_antisymm Ideal.le_radical
    rintro a ⟨n,hn⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact IsNilpotent.eq_zero ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  refine ⟨?_,?_⟩
  · intro R _ _ x hx
    rw [on_iff,←he]
    exact e.trace R x hx
  · unfold Coord
    rw [←he]
    exact hn

variable [Algebra.FiniteType K B] [FiniteDimensional K E] [IsGalois K E] [IsAlgClosed L]

theorem Cover.formula_rank (h : Cover π) (hs : SmoothConnected H) (d : SplitRegular p H E L)
    (hg : Generated p H L) (hf : EquationRank p (H.extendField L)) :
    h.Formula p := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨b,hd⟩ := d.data hs
  let := b.domain (L := L) hs
  let e := scalarEquiv (p := p) (G := H) (L := L)
  let := Function.Injective.isDomain e.symm e.symm.injective
  obtain ⟨he,hn⟩ := hf.cut (hs.extend L).smooth
  exact h.formula hs b hg hd he hn

theorem Cover.formula_characters (h : Cover π) (hs : SmoothConnected H) (d : SplitRegular p H E L)
    (hg : Generated p H L) (hf : CharacterRank (H.extendField L)) :
    h.Formula p := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  exact h.formula_rank hs d hg (hf.equations p)

end PhaseTwo.ManuscriptPicard.Unipotent
