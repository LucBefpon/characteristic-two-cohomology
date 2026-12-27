import CanonicalOrbitInclusion
import CanonicalOrbitTop

/-!
# Relative duality on the Lie normalization, with its rational action

Take the face and any intrinsic generator provided by the main theorem.
This yields a single comparison satisfying both fraction evaluation and
rational equivariance. The representation on Hom is specified by its
action on each argument. No additional finite-duality input is needed.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.TheoremD
open CharTwo.AstraSprint.Lines (Null)
open CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Extension
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptVolume
open _root_.PhaseTwo.OrbitFieldStabilizer
open scoped Classical TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (x : Null G)

variable {d : F.Data} {J : Finset F.P} {j : ℤ}

/-- A single equivalence has the fraction formula, uniqueness and the Hom action.
The indexed rings, two grading actions and dimension are specified explicitly
to avoid extensive unfolding of the orbit coordinate quotients. -/
theorem orbit_evaluation (hj : OppositionStable d J)
    (hl : FaceConclusion.{0} red d J (lieAct red x) (lieU red x))
    {w : Omega (ordinaryIndex red x) (D_J d J) j} (hw : Generates w) :
    letI := (incl red x).toAlgebra
    RelativeSections (B := ↥(lieRing red x)) (R := ↥(S red x)) (G := G)
      (n := D_J d J) (w := w) (X := ringAction red x) (Y := baseAction red x)
      (U := ordinaryIndex red x) (V := baseIndex red x)
      (PhaseTwo.ManuscriptVolume.grading red x) (ordinaryGrading red x)
      (action_graded red x) (base_graded red x) (d.degree (deltaFace d J)) hw :=
  along_inclusion (B := ↥(lieRing red x)) (R := ↥(S red x)) (G := G)
    (n := D_J d J) (w := w) (X := ringAction red x) (Y := baseAction red x)
    (U := ordinaryIndex red x) (V := baseIndex red x)
    (incl red x) (G.separating_of_smooth red.smooth)
    (PhaseTwo.ManuscriptVolume.grading red x) (ordinaryGrading red x)
    (action_graded red x) (base_graded red x) (scale red x) (twistB red x)
    (d.degree (deltaFace d J)) hw (fixed red x d w hw)
    (fun _ hv => base_fixed (d := d) red x hv) (numerator red x hj hl hw)
    (graded_top red x hl.ring.strong (j := d.degree (deltaFace d J)-j))
    (trace_test (d := d) red x (j := d.degree (deltaFace d J)-j))

#print axioms CanonicalOrbit.orbit_evaluation

end
end CanonicalOrbit
