import PhaseTwo.RepCFacePair
import PhaseTwo.RepCFaceChange
import PhaseTwo.COrderNested

/-!
# Compatibility with orbit inclusions

Use the actual restrictions of invariant functions. For either side,
the induced map on every height row is restriction of Cartan coefficients
to the smaller face.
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

variable {red : G.Reductive} {x y : Null G} {L : Finset F.P}
    {u : d.UpperIso (G.cupUntwist red.smooth)} {v : d.HeightIso (G.cupUntwist red.smooth)}

theorem lie_nested (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    PointEquivariant (firstUntwist (lieAct red x) red.smooth)
      (firstUntwist (lieAct red y) red.smooth) (mapU (lieRestriction red h)) :=
  quotient_points (lieU_surj red x) (lieU_equiv red x) (lieU_equiv red y) (fun _ => rfl)

theorem group_nested (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    PointEquivariant (firstUntwist (groupAction red x) red.smooth)
      (firstUntwist (groupAction red y) red.smooth) (mapU (groupRestriction red h)) :=
  quotient_points (groupU_surj red x) (groupU_equiv red x) (groupU_equiv red y) (fun _ => rfl)

theorem nested_face (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y)
    (a : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (b : FaceConclusion.{u} red d L (lieAct red y) (lieU red y)) :
    FaceData.face d L ≤ FaceData.face d J := by
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  exact face_le_of_factor u (a.survives u) (b.survives u)
    (q := mapU (lieRestriction red h)) (fun _ => rfl)

theorem nested_height (h : coneIdeal x ≤ coneIdeal y)
    (a : PairedFaceActions red x J u v) (b : PairedFaceActions red y L u v) :
    let p := (faceProj d L b.roots).comp (faceIncl d J)
    RationalArrow a.common b.common p ∧
    RationalArrow a.lieHeight b.lieHeight (grRes (lie_nested red h)) ∧
    RationalArrow a.groupHeight b.groupHeight (grRes (group_nested red h)) ∧
    b.lieRows.equiv.toAlgHom.comp (grRes (lie_nested red h)) = p.comp a.lieRows.equiv.toAlgHom ∧
    b.groupRows.equiv.toAlgHom.comp (grRes (group_nested red h)) = p.comp a.groupRows.equiv.toAlgHom := by
  obtain ⟨hl,hp,ht⟩ := face_change a.retract a.lie b.lie (lie_nested red h) (fun _ => rfl)
  obtain ⟨hg,_,hw⟩ := face_change a.retract a.group b.group (group_nested red h) (fun _ => rfl)
  exact ⟨hp,hl,hg,ht,hw⟩

theorem nested_lie_upper (h : coneIdeal x ≤ coneIdeal y)
    (a : PairedFaceActions red x J u v) (b : PairedFaceActions red y L u v)
    (p : d.upperInvariants (firstUntwist (lieAct red x) red.smooth))
    (q : d.upperInvariants (firstUntwist (lieAct red y) red.smooth))
    (hp : mapU (lieRestriction red h) p.val = q.val)
    (i : F.P) (hi : i ∈ FaceData.face d L) (hj : i ∈ FaceData.face d J) :
    (b.lieUpper.equiv q).coeff ⟨i,hi⟩ = (a.lieUpper.equiv p).coeff ⟨i,hj⟩ := by
  obtain ⟨z,hz⟩ := a.lieUpper.onto p
  have he : lieU red y z.val = q.val := (congrArg (mapU (lieRestriction red h)) hz).trans hp
  exact (b.lieUpper.restrict z q he ⟨i,hi⟩).trans (a.lieUpper.restrict z p hz ⟨i,hj⟩).symm

theorem nested_group_upper (h : coneIdeal x ≤ coneIdeal y)
    (a : PairedFaceActions red x J u v) (b : PairedFaceActions red y L u v)
    (p : d.upperInvariants (firstUntwist (groupAction red x) red.smooth))
    (q : d.upperInvariants (firstUntwist (groupAction red y) red.smooth))
    (hp : mapU (groupRestriction red h) p.val = q.val)
    (i : F.P) (hi : i ∈ FaceData.face d L) (hj : i ∈ FaceData.face d J) :
    (b.groupUpper.equiv q).coeff ⟨i,hi⟩ = (a.groupUpper.equiv p).coeff ⟨i,hj⟩ := by
  obtain ⟨z,hz⟩ := a.groupUpper.onto p
  have he : groupU red y z.val = q.val := (congrArg (mapU (groupRestriction red h)) hz).trans hp
  exact (b.groupUpper.restrict z q he ⟨i,hi⟩).trans (a.groupUpper.restrict z p hz ⟨i,hj⟩).symm


end PhaseTwo.Rep
