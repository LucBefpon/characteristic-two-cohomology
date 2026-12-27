import PhaseTwo.Ground
import PhaseTwo.DerivedCoverGeometric

/-!
# The absolute criterion over a possibly imperfect field
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.PhaseTwo.AC

variable [CharP K 2] [Algebra.FiniteType K A]

theorem after_extension_iff (red : G.Reductive) (L : Type) [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] :
    TypeACOnly (G.extendField L) ∧ EtaleCover ((Commutator.group red).extendField L) ↔
      TypeACEtaleCover (red.extendField L) := by
  let := Commutator.finite red
  obtain ⟨e,_⟩ := Commutator.geometric L red
  rw [← EtaleCover.iso_iff e,hull_iff (red.extendField L)]

theorem geometric_absolute_iff (red : G.Reductive) :
    TypeACOnly (G.extendField (AlgebraicClosure K)) ∧
      EtaleCover ((Commutator.group red).extendField (AlgebraicClosure K)) ↔
      Ground.Absolute red := after_extension_iff red (AlgebraicClosure K)

theorem Absolute.geometric (red : G.Reductive) (h : Absolute red) : Ground.Absolute red := by
  let := Commutator.finite red
  exact (geometric_absolute_iff red).mp ⟨h.1,h.2.geometric⟩

theorem absolute_iff (red : G.Reductive) (hd : Descent (Commutator.group red)) :
    Absolute red ↔ Ground.Absolute red := by
  let := Commutator.finite red
  rw [Absolute,hd.ground_iff,geometric_absolute_iff red]

end
end PhaseTwo.DerivedCover

