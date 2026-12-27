import PhaseTwo.ManuscriptPicardGenerators

/-!
# The Picard formula for a full unipotent variety after split reduction

The remaining group-theoretic and geometric inputs are stated on
the covering group, its Borel and its unipotent radical. In particular
the Springer presentation, the absence of Picard classes upstairs and
the entire descent argument are consequences.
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

namespace Cover

variable (h : Cover π)

def Formula (p : ℕ) (h : Cover π) : Prop :=
  ∃ (_ : IsDomain (Coord p G)) (s : Preserves p (inclusion π h.finite))
    (hq : s.action.Quotient (pull p π)) (hu : ScalarUnits K (Coord p H))
    (φ : ClassGroup (Coord p G) ≃* Characters (connected π h.finite).scheme),
    ∀ x χ, φ x = χ ↔ (Action.grading hq (identity p H) hu).Classifies x χ

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [FiniteDimensional K E] [IsGalois K E] [IsAlgClosed L]

theorem formula (hs : SmoothConnected H) (d : SplitBorel p H E)
    (hg : Generated p H L) (hd : DenseClass p H L)
    (he : TraceCut p (H.extendField L)) (hn : IsIntegrallyClosed (Coord p (H.extendField L))) :
    h.Formula p := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (hs.extend L).domain p
  let := d.domain (L := L) hs
  let := d.normal (L := L) hs
  have u := d.springer (L := L) hs
  obtain ⟨ht,s,hq,e,he⟩ := h.classify (d.paths hg) he hd u
  exact ⟨ht,s,hq,u.units (identity p H),e,he⟩

omit [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Formula.equiv (hφ : h.Formula p) :
    ∃ (_ : IsDomain (Coord p G)), Nonempty (ClassGroup (Coord p G) ≃*
      Characters (connected π h.finite).scheme) := by
  obtain ⟨ht,_,_,_,e,_⟩ := hφ
  exact ⟨ht,⟨e⟩⟩

end Cover
end PhaseTwo.ManuscriptPicard.Unipotent
