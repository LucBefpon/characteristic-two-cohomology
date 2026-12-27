import PhaseTwo.DRefineCartan
import PhaseTwo.DRefineCriterion

/-! # Flag independence of both conditions, separately -/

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
variable [IsAlgClosed K] {F : G.Flag}


theorem type_independent {J : G.Flag} (red : G.Reductive) (d : F.Data) (b : J.Data) :
    TypeAC d ↔ TypeAC b := by
  obtain ⟨g,⟨c⟩⟩ := AffineGroup.Isomorphism.inner_alignment red F J
  exact type_transport c d b red red

theorem type_only (red : G.Reductive) (d : F.Data) :
    TypeACOnly G ↔ TypeAC d :=
  ⟨fun h => h F d, fun h _ b => (type_independent red d b).mp h⟩

theorem geometric_etale (red : G.Reductive) (d : F.Data) :
    EtaleCover (Commutator.group red) ↔ EtaleDerivedCover d := by
  constructor
  · rintro ⟨B,_,_,_,Y,π,hπ,he⟩
    exact (hπ.commutator_etale_iff red d).mp he
  · obtain ⟨B,_,_,_,Y,π,hπ⟩ := derived_exists_cover red
    exact fun h => ⟨B,inferInstance,inferInstance,inferInstance,Y,π,hπ,
      (hπ.commutator_etale_iff red d).mpr h⟩

theorem etale_independent {J : G.Flag} (red : G.Reductive) (d : F.Data) (b : J.Data) :
    EtaleDerivedCover d ↔ EtaleDerivedCover b :=
  (geometric_etale red d).symm.trans (geometric_etale red b)

omit [IsAlgClosed K] in
theorem ground_etale {L : Type} [Field L] [Algebra K L] [IsAlgClosed L]
    {J : (G.extendField L).Flag} (red : G.Reductive) (d : J.Data) :
    GroundCover (Commutator.group red) ↔ EtaleDerivedCover d := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  constructor
  · rintro ⟨B,_,_,_,Y,π,hπ,he,_⟩
    exact (derived_cover_diagonal red hπ d).2.2.mp he
  · obtain ⟨B,_,_,_,Y,π,hπ⟩ := derived_exists_cover red
    exact fun h => ⟨B,inferInstance,inferInstance,inferInstance,Y,π,hπ,
      (derived_cover_diagonal red hπ d).2.2.mpr h,
      (derived_cover_scalar red hπ (AlgebraicClosure K)).simply⟩

omit [IsAlgClosed K] in
theorem ground_independent {L M : Type} [Field L] [Field M] [Algebra K L] [Algebra K M]
    [IsAlgClosed L] [IsAlgClosed M] {J : (G.extendField L).Flag} {H : (G.extendField M).Flag}
    (red : G.Reductive) (d : J.Data) (b : H.Data) :
    EtaleDerivedCover d ↔ EtaleDerivedCover b :=
  (ground_etale red d).symm.trans (ground_etale red b)


end
end PhaseTwo.DRefine
