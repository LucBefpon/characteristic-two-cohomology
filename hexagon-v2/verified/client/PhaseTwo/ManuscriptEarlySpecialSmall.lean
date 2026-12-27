import PhaseTwo.ManuscriptEarlySpecialRank
import PhaseTwo.ManuscriptSquaresOrbits

/-! # Smooth stabilizers and equality with squares below half rank -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

theorem small (x : Null (group K n)) (h : 2 * rk x < n+1) :
    let red := reductive K n
    (lieAct red x).lieInvariants = squares K (AstraSprint.Orbit.Coord x.property) ∧
    (groupAction red x).lieInvariants = squares K (GroupCoord red x) ∧
    ((onN K n).schemeStabilizer (coneEval x.val x.property)).scheme.Smooth ∧
    (((group K n).involutionAction red.smooth).schemeStabilizer (atE red x)).scheme.Smooth ∧
    IsIntegrallyClosed (AstraSprint.Orbit.Coord x.property) ∧ IsIntegrallyClosed (GroupCoord red x) := by
  let red := reductive K n
  let := _root_.PhaseTwo.Multiplicity.lie_finite red x
  let := _root_.PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨a⟩ := label K x
  rw [a.rank] at h
  obtain ⟨J,_,_,_,_,_,_,lc,gc⟩ := covers_at_open red (data K n) x a.g a.ho a.hw
  have sl : ((lieAct red x).schemeStabilizer
      (move (lieAct red x) (AstraSprint.Orbit.atRep x.property) a.g)).scheme.Smooth := by
    apply lc.row.smooth_of_full_rank red.smooth
    simpa only [a.defect h,Nat.add_zero] using lc.rank
  have sg : ((groupAction red x).schemeStabilizer
      (move (groupAction red x) (groupPoint red x) a.g)).scheme.Smooth := by
    apply gc.row.smooth_of_full_rank red.smooth
    simpa only [a.defect h,Nat.add_zero] using gc.rank
  obtain ⟨ng,nl⟩ := both_normal K x
  have hl := lc.squares_iff.mpr ⟨lc.stabilizer ▸ sl,nl⟩
  have hg := gc.squares_iff.mpr ⟨gc.stabilizer ▸ sg,ng⟩
  have sep := (group K n).separating_of_smooth red.smooth
  have eqL := SubgroupEquations.ext (CReview.stabilizer_model sep (cone_model red.smooth x.property))
  have eqG := SubgroupEquations.ext (CReview.stabilizer_model sep (group_model red x))
  change _ ∧ _ ∧ (((group K n).coneAction red.smooth).schemeStabilizer _).scheme.Smooth ∧ _
  rw [← eqL,← eqG]
  exact ⟨hl,hg,ManuscriptSquares.smooth _ _ a.g sl,ManuscriptSquares.smooth _ _ a.g sg,nl,ng⟩

end
end PhaseTwo.Manuscript.Special
