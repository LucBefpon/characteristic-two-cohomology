import PhaseTwo.ManuscriptSquaresRestriction
import PhaseTwo.ManuscriptSquaresMotion

/-!
# Smooth stabilizers and normality for both families of orbit closures when the defect vanishes
-/
namespace PhaseTwo.ManuscriptSquares
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

open CharTwo.PhaseTwo.AC

open _root_.PhaseTwo.ManuscriptOrbit

theorem all_orbits (red : G.Reductive) (x : Null G) (hf : d.f = 0) :
    (lieAct red x).lieInvariants = squares K (Coord x.property) ∧
    (groupAction red x).lieInvariants = squares K (GroupCoord red x) ∧
    ((G.coneAction red.smooth).schemeStabilizer (coneEval x.val x.property)).scheme.Smooth ∧
    ((G.involutionAction red.smooth).schemeStabilizer (atE red x)).scheme.Smooth ∧
    IsIntegrallyClosed (Coord x.property) ∧ IsIntegrallyClosed (GroupCoord red x) := by
  let := Multiplicity.lie_finite red x
  let := Multiplicity.group_finite red x
  obtain ⟨hl,hg⟩ := paired red x hf
  obtain ⟨g,w,_,_,J,_,_,_,_,_,_,lc,gc⟩ := covers red d x
  obtain ⟨sl,nl⟩ := lc.squares_iff.mp hl
  obtain ⟨sg,ng⟩ := gc.squares_iff.mp hg
  rw [← lc.stabilizer] at sl
  rw [← gc.stabilizer] at sg
  have sep := G.separating_of_smooth red.smooth
  have eqL := SubgroupEquations.ext (CReview.stabilizer_model sep (cone_model red.smooth x.property))
  have eqG := SubgroupEquations.ext (CReview.stabilizer_model sep (group_model red x))
  rw [← eqL,← eqG]
  exact ⟨hl,hg,smooth _ _ g sl,smooth _ _ g sg,nl,ng⟩

end
end PhaseTwo.ManuscriptSquares
