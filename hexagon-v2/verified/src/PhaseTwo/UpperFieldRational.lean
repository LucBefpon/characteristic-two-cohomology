import PhaseTwo.UpperFieldRadical
import PhaseTwo.UpperFieldTheorem

/-!
# Highest vectors over any field for a given geometric maximal unipotent

Geometric identification with the radical of a Borel gives a monoid
algebra after scalar extension. Supplying a matching torus gives the
weight-graded monoid algebra over the original field.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField
variable (red : G.Reductive) {v : H.Hom G.frobeniusTwist}
    (P : (G.frobeniusTwist.extendField L).Flag)

variable {C : Type} [CommRing C] [Algebra L C] [IsReduced C] {D : AffineGroup L C}
    {f : D.Hom (G.frobeniusTwist.extendField L)} {u : (H.extendField L).Hom D}
    (hf : f.ClosedImmersion) (hu : u.UnipotentRadical) (he : v.scalarExtension L = f.comp u)

include hf hu he

theorem highest_radical
    (hp : (G.frobeniusTwist.extendField L).Borel (f.point (R := L)).range) :
    ∃ (F : (G.extendField L).Flag) (d : F.Data), Upper v F ∧ Nonempty (Triple red v d) := by
  obtain ⟨F,h⟩ := arbitrary_radical red hf hu he hp
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  exact ⟨F,d,h,highest red h d⟩

theorem highest_radical_split
    (hp : (f.point (R := L)).range = P.plus)
    {σ : (splitTorus K P.rank).Hom G.frobeniusTwist}
    (hs : ∀ t, (σ.scalarExtension L).point (parameter K t) = P.T.τ t)
    (d : (ordinaryFlag red P).Data) :
    ∃ t : Triple red v d, Nonempty (SplitTriple t) :=
  highest_split red (intrinsic_radical red P hf hu he hp) d ((matches_iff red P).mpr hs)

end PhaseTwo.UpperField
