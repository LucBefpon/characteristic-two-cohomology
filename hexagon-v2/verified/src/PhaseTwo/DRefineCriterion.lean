import PhaseTwo.DRefineAbsolute

/-! # The one-flag criterion with an actual covering morphism -/

namespace PhaseTwo.DRefine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}


theorem geometric_at [IsAlgClosed K] {F : G.Flag} (red : G.Reductive) (d : F.Data) :
    DerivedCover.Geometric red ↔ TypeAC d ∧ EtaleCover (Commutator.group red) := by
  refine ⟨fun h => ⟨h.1 F d,h.2⟩,?_⟩
  rintro ⟨hd,R,_,_,_,Y,π,hπ,he⟩
  exact (geometric_cover_iff red hπ d).mpr ⟨hd,he⟩

theorem absolute_at {L : Type} [Field L] [Algebra K L] [IsAlgClosed L]
    {F : (G.extendField L).Flag} (red : G.Reductive) (d : F.Data) :
    DerivedCover.Absolute red ↔ TypeAC d ∧ GroundCover (Commutator.group red) := by
  refine ⟨fun h => ⟨((absolute_datum_iff red d).mp h).1,h.2⟩,?_⟩
  rintro ⟨hd,R,_,_,_,Y,π,hπ,he,_⟩
  exact (absolute_cover_iff red hπ d).mpr ⟨hd,he⟩

theorem absolute_varieties {L : Type} [Field L] [Algebra K L] [IsAlgClosed L]
    {F : (G.extendField L).Flag} (red : G.Reductive) (d : F.Data) :
    TypeAC d ∧ GroundCover (Commutator.group red) ↔ AbstractVarietyIso K G :=
  (absolute_at red d).symm.trans ((theoremD_scheme_field red).out 1 2)

theorem independent {L M : Type} [Field L] [Field M] [Algebra K L] [Algebra K M]
    [IsAlgClosed L] [IsAlgClosed M] {F : (G.extendField L).Flag} {J : (G.extendField M).Flag}
    (red : G.Reductive) (d : F.Data) (b : J.Data) :
    TypeAC d ∧ EtaleDerivedCover d ↔ TypeAC b ∧ EtaleDerivedCover b :=
  (absolute_datum_iff red d).symm.trans (absolute_datum_iff red b)

end
end PhaseTwo.DRefine
