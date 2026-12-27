import PhaseTwo.UpperFieldAbsolute
import PhaseTwo.UpperFieldInside

/-! # Ground-field maximality for the subgroup used by the highest-vector theorem -/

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
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)
variable {v : H.Hom G.frobeniusTwist}

include red

theorem Upper.ground_maximal (h : Upper v F) (hv : v.ClosedImmersion) :
    MaximalUnipotent v :=
  (h.maximal red hv).descend (separating_of_smooth _ ((twist_red red).extendField L).smooth)

theorem Matches.ground_maximal :
    MaximalUnipotent (hs.subgroup red d).incl :=
  (hs.subgroup_upper red d).ground_maximal red (hs.subgroup red d).immersion

theorem highest_absolute (hv : MaximalUnipotent (v.scalarExtension L)) :
    MaximalUnipotent v ∧ ∃ (F : (G.extendField L).Flag) (d : F.Data),
      Upper v F ∧ Nonempty (Triple red v d) :=
  ⟨hv.descend (separating_of_smooth _ ((twist_red red).extendField L).smooth),
    highest_maximal red hv⟩

end PhaseTwo.UpperField
