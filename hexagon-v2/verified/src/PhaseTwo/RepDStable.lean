import PhaseTwo.DOrbit
import PhaseTwo.D

/-!
# Prescribed affine-space factors in Theorem D

The equivalences hold for every fixed dimension, including dimension
zero. The full statement only uses absolute types.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.Extension.Integration
open CharTwo.ExtensionA204.ChowObstruction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Criteria

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem full_affine_space (red : G.Reductive) (j : ℕ) :
    Ground.Absolute red ↔
      Nonempty (MvPolynomial (Fin j) G.Involutions ≃ₐ[K] MvPolynomial (Fin j) G.Cone) := by
  constructor
  · intro h
    obtain ⟨e⟩ := Ground.iso_of_absolute red h
    exact ⟨MvPolynomial.mapAlgEquiv (Fin j) e⟩
  intro h
  have he : StableAbstractVarietyIso K G → Ground.Absolute red :=
    ((theoremD_field red).out 3 1).mp
  exact he ⟨j,h⟩

variable [IsAlgClosed K]

theorem orbit_affine_space (red : G.Reductive) (x : Null G) (j : ℕ) :
    letI := coord_domain red x
    letI := group_domain red x
    OrbitAbstract red x ↔
      Nonempty
        (MvPolynomial (Fin j) (integralClosure (GroupCoord red x) (FractionRing (GroupCoord red x))) ≃ₐ[K]
         MvPolynomial (Fin j) (integralClosure (Coord x.property) (FractionRing (Coord x.property)))) := by
  let := coord_domain red x
  let := group_domain red x
  constructor
  · rintro ⟨e⟩
    exact ⟨MvPolynomial.mapAlgEquiv (Fin j) e⟩
  intro h
  have he : OrbitStable red x → OrbitAbstract red x := ((orbit_geometry red x).out 3 2).mp
  exact he ⟨j,h⟩

end PhaseTwo.Rep
