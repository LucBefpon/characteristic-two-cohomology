import PhaseTwo.DRefineUnique

/-! # Canonical normalized actions on the full cone and any Lie orbit closure -/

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


abbrev NormalRing (B : Type) [CommRing B] := integralClosure B (FractionRing B)

abbrev inclusion (K B : Type) [Field K] [CommRing B] [Algebra K B] :
    B →ₐ[K] NormalRing B :=
  IsScalarTower.toAlgHom K B _

theorem cone_unique (red : G.Reductive) :
    ∃! Z : G.AlgebraAction (NormalRing G.Cone),
      Lift (G.coneAction red.smooth) (inclusion K G.Cone) Z := by
  obtain ⟨_,h,_⟩ := cone_literal_tests red
  exact existsUnique_lift (G.separating_of_smooth red.smooth) h

theorem orbit_unique (red : G.Reductive) (x : Null G) :
    ∃! Z : G.AlgebraAction (NormalRing (Coord x.property)),
      Lift (closureAction red.smooth x.property) (inclusion K (Coord x.property)) Z := by
  obtain ⟨_,h,_⟩ := orbit_literal_tests red x
  exact existsUnique_lift (G.separating_of_smooth red.smooth) h

def coneAction (red : G.Reductive) : G.AlgebraAction (NormalRing G.Cone) :=
  (cone_unique red).choose

def orbitAction (red : G.Reductive) (x : Null G) : G.AlgebraAction (NormalRing (Coord x.property)) :=
  (orbit_unique red x).choose

theorem cone_eq_iff (red : G.Reductive) {Z : G.AlgebraAction (NormalRing G.Cone)} :
    Lift (G.coneAction red.smooth) (inclusion K G.Cone) Z ↔ Z = coneAction red :=
  ⟨(cone_unique red).choose_spec.2 Z,
    fun h => h.symm ▸ (cone_unique red).choose_spec.1⟩

theorem orbit_eq_iff (red : G.Reductive) (x : Null G)
    {Z : G.AlgebraAction (NormalRing (Coord x.property))} :
    Lift (closureAction red.smooth x.property) (inclusion K (Coord x.property)) Z ↔
      Z = orbitAction red x :=
  ⟨(orbit_unique red x).choose_spec.2 Z,
    fun h => h.symm ▸ (orbit_unique red x).choose_spec.1⟩

theorem cone_spec (red : G.Reductive) :
    Normalizes (G.coneAction red.smooth) (coneAction red) (inclusion K G.Cone) := by
  obtain ⟨_,h,_⟩ := cone_literal_tests red
  exact (normalization_iff_lift (G.separating_of_smooth red.smooth) h).mpr
    (cone_unique red).choose_spec.1

theorem orbit_spec (red : G.Reductive) (x : Null G) :
    Normalizes (closureAction red.smooth x.property) (orbitAction red x)
      (inclusion K (Coord x.property)) := by
  obtain ⟨_,h,_⟩ := orbit_literal_tests red x
  exact (normalization_iff_lift (G.separating_of_smooth red.smooth) h).mpr
    (orbit_unique red x).choose_spec.1

end
end PhaseTwo.DRefine
