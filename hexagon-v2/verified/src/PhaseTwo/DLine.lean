import PhaseTwo.DLineFull
import PhaseTwo.DLineAction
import PhaseTwo.ACCriterion

/-! # Theorem D (3), on each paired orbit and at dense points -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]


open CharTwo.AstraSprint.TheoremD CharTwo.Extension.OrbitGeometry
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open CharTwo.OrbitOpen

variable (red : G.Reductive) (x : Null G)

theorem test_equivalences : List.TFAE [
    FixesKernelAt red x, ∀ t, FixesAt red x t,
    ∃ g t, t ≠ 0 ∧ FixesAt red (tr x g) t,
    ∀ g t, FixesAt red (tr x g) t,
    FixesOnTests red x,
    CentralAt red x, CentralLine red x,
    Centralizes (curve red x) (groupCenter red x),
    EqualSchemeStabilizers red x,
    OpenOrbitRational red x, OpenExpIso red x] := by
  tfae_have 1 ↔ 2 := (full_tests red x).out 1 2
  tfae_have 1 ↔ 3 := (orbit_tests red x).out 1 5
  tfae_have 1 ↔ 4 := (orbit_tests red x).out 1 4
  tfae_have 1 ↔ 5 := acts_on_tests red x
  tfae_have 1 ↔ 6 := (full_tests red x).out 1 3
  tfae_have 1 ↔ 7 := (full_tests red x).out 1 4
  tfae_have 1 ↔ 8 := (full_tests red x).out 1 6
  tfae_have 1 ↔ 9 := (full_tests red x).out 1 7
  tfae_have 1 ↔ 10 := (open_orbit_tests red x).out 3 1
  tfae_have 1 ↔ 11 := (open_orbit_tests red x).out 3 2
  tfae_finish

theorem all_tests : ExpActsTriviallyOnKerAd red ↔ ∀ z, FixesOnTests red z := by
  rw [all_lines]
  exact forall_congr' fun z => (all_scalars red z).trans (acts_on_tests red z)

theorem dense_test (hd : DenseConeOrbit red x) {t : K} (ht : t ≠ 0) :
    FixesAt red x t ↔ ExpActsTriviallyOnKerAd red := by
  rw [nonzero_scalar red x ht,single_point_iff red hd,
    CharTwo.PhaseTwo.AC.independent_iff_typeACEtaleCover]
  exact (CharTwo.PhaseTwo.AC.first_four red).out 4 3


end
end PhaseTwo.DLine
