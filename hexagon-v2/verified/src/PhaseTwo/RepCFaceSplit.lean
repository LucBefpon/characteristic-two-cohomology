import PhaseTwo.RepCFacePair
import PhaseTwo.RepCFaceChange
import PhaseTwo.CAlgebra

/-!
# The splitting identifies the two rational height comparisons

The untwist of the restricted exponential pullback induces the identity
in the common face coordinates on the graded algebra and on highest vectors.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P}

open CharTwo.Extension
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
universe u

variable {red : G.Reductive} {x : Null G}
    {u : d.UpperIso (G.cupUntwist red.smooth)} {v : d.HeightIso (G.cupUntwist red.smooth)}
    {e : lieRing red x ≃ₐ[K] groupRing red x}

theorem splitting_untwist (he : RestrictedSplitting red x e) :
    PointEquivariant (firstUntwist (lieAct red x) red.smooth)
      (firstUntwist (groupAction red x) red.smooth) (mapU e.toAlgHom) :=
  quotient_points (lieU_surj red x) (lieU_equiv red x) (groupU_equiv red x)
    (fun z => congrArg (Untwist.of K _) (he.descends z.val))

theorem split_face_height (a : PairedFaceActions red x J u v) (he : RestrictedSplitting red x e) :
    RationalArrow (firstUntwist (lieAct red x) red.smooth)
      (firstUntwist (groupAction red x) red.smooth) (mapU e.toAlgHom) ∧
    RationalArrow a.lieHeight a.groupHeight (grRes (splitting_untwist he)) ∧
    grRes (splitting_untwist he) = (a.lieRows.equiv.trans a.groupRows.equiv.symm).toAlgHom :=
  ⟨rational_arrow_ground (G.separating_of_smooth red.smooth) (splitting_untwist he),
    graded_partner a.retract a.lie a.group (splitting_untwist he)
      (fun z => congrArg (Untwist.of K _) (he.descends z.val))⟩

theorem split_face_upper (a : PairedFaceActions red x J u v) (he : RestrictedSplitting red x e)
    (p : d.upperInvariants (firstUntwist (lieAct red x) red.smooth))
    (q : d.upperInvariants (firstUntwist (groupAction red x) red.smooth))
    (hp : mapU e.toAlgHom p.val = q.val) :
    a.groupUpper.equiv q = a.lieUpper.equiv p := by
  obtain ⟨z,hz⟩ := a.lieUpper.onto p
  have h : groupU red x z.val = q.val := by
    rw [← hp,← hz]
    exact congrArg (Untwist.of K _) (he.descends z.val.val).symm
  apply AddMonoidAlgebra.ext
  exact Finsupp.ext fun i =>
    (a.groupUpper.restrict z q h i).trans (a.lieUpper.restrict z p hz i).symm


end PhaseTwo.Rep
