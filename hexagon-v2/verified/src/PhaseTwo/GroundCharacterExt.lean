import PhaseTwo.GroundCharacterIso
import PhaseTwo.GroundCharacterScalar
import PhaseTwo.GroundFiltrationDegree
import CharTwo.CharacterSeries

/-! # Ground characters on Ext, bar classes and the canonically graded Tate algebra -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    {r : ℕ} (τ : (splitTorus K r).Hom G.frobeniusTwist)

def extChar (q : ℕ) : AddMonoidAlgebra ℤ (Lattice r) :=
  characterOf τ (derived red.smooth) (G.FirstExtq q) (ABDimension.finite_degree red q)

def barChar (q : ℕ) : AddMonoidAlgebra ℤ (Lattice r) :=
  characterOf τ (bar red.smooth) (G.Hq q) (ABDimension.bar_finite red q)

def tateChar (q : ℕ) : AddMonoidAlgebra ℤ (Lattice r) :=
  characterOf τ (tate red.smooth) (ABReview.tatePiece red q) (ABDimension.tate_finite red q)

theorem bar_eq (q : ℕ) : barChar red τ q = extChar red τ q :=
  by_iso τ (e := G.barExt) ⟨bar_to_derived red.smooth,derived_to_bar red.smooth⟩
    (G.barExt_degree q) _ _

theorem tate_eq (q : ℕ) : tateChar red τ q = extChar red τ q :=
  (by_iso τ (e := splitting red) ⟨splitting_forward red,splitting_backward red⟩
    (P := G.FirstExtq q) (Q := ABReview.tatePiece red q) rfl
    (ABDimension.finite_degree red q) (ABDimension.tate_finite red q)).symm

variable [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (d : F.Data) (hs : Matches F σ)

include hs in
theorem ext_eq (q : ℕ) : extChar red σ q = d.extChar (red.extendField L) q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro b
  rw [extChar,coeff,d.extChar_coeff]
  exact congrArg Nat.cast (rank hs (GroundFiltration.extGeo red L) d (G.FirstExtq q)
    (GroundFiltration.ext_piece_base (G := G) L q) (ABDegree.finite_piece (red.extendField L) q) b)

end
end PhaseTwo.GroundCharacter
