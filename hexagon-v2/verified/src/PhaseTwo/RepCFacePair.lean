import PhaseTwo.RepCFaceHighest
import PhaseTwo.RepCFaceProjection

/-!
# A shared rational face action for both closures

Every pair uses the very same translation coaction on the surviving face.
The coordinates of the ambient highest vectors and the height comparison
can be prescribed independently.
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

structure PairedFaceActions (red : G.Reductive) (x : Null G) (J : Finset F.P)
    (u : d.UpperIso (G.cupUntwist red.smooth)) (v : d.HeightIso (G.cupUntwist red.smooth)) where
  roots : J ⊆ d.roots
  ambient : G.AlgebraAction (d.GrW (G.cupUntwist red.smooth))
  cartan : G.AlgebraAction d.Cartan
  common : G.AlgebraAction (cartanFace d J)
  retract : FaceRetract (G.separating_of_smooth red.smooth) v roots ambient cartan common
  lieHeight : G.AlgebraAction (d.GrW (firstUntwist (lieAct red x) red.smooth))
  groupHeight : G.AlgebraAction (d.GrW (firstUntwist (groupAction red x) red.smooth))
  lieRows : Rows d J (firstUntwist (lieAct red x) red.smooth)
  groupRows : Rows d J (firstUntwist (groupAction red x) red.smooth)
  lie : FaceRestriction v roots ambient common (lieU_equiv red x) lieHeight lieRows
  group : FaceRestriction v roots ambient common (groupU_equiv red x) groupHeight groupRows
  lieUpper : SchemeUpperProjection red J u (firstUntwist (lieAct red x) red.smooth) (lieU red x)
  groupUpper : SchemeUpperProjection red J u (firstUntwist (groupAction red x) red.smooth)
    (groupU red x)
  lieGood : ∃ f : d.GoodFiltration (firstUntwist (lieAct red x) red.smooth),
    f.Rational (G.separating_of_smooth red.smooth)
  groupGood : ∃ f : d.GoodFiltration (firstUntwist (groupAction red x) red.smooth),
    f.Rational (G.separating_of_smooth red.smooth)

theorem paired_face_actions (red : G.Reductive) (x : Null G) (hj : OppositionStable d J)
    (hl : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hg : FaceConclusion.{u} red d J (groupAction red x) (groupU red x))
    (u : d.UpperIso (G.cupUntwist red.smooth)) (v : d.HeightIso (G.cupUntwist red.smooth)) :
    Nonempty (PairedFaceActions red x J u v) := by
  let := coord_domain red x
  let := group_domain red x
  let : IsDomain (Untwist K (lieRing red x)) := inferInstanceAs (IsDomain (lieRing red x))
  let : IsDomain (Untwist K (groupRing red x)) := inferInstanceAs (IsDomain (groupRing red x))
  have hJ : J ⊆ d.roots := hj.1.trans fun _ h => (mem_simpleRoots.mp h).1
  obtain ⟨Q,T,Z,a⟩ := face_retract (G.separating_of_smooth red.smooth) v hJ
  obtain ⟨P,r,b⟩ := face_restriction red a (lieU_equiv red x) u (lift_lie red d x) hj (hl.survives u)
  obtain ⟨W,s,c⟩ := face_restriction red a (groupU_equiv red x) u (lift_group red d x) hj (hg.survives u)
  obtain ⟨l⟩ := scheme_upper_projection red u (lieU_equiv red x) (hl.survives u) (lift_lie red d x)
  obtain ⟨g⟩ := scheme_upper_projection red u (groupU_equiv red x) (hg.survives u) (lift_group red d x)
  obtain ⟨f₁⟩ := hl.good
  obtain ⟨f₂⟩ := hg.good
  exact ⟨⟨hJ,Q,T,Z,a,P,W,r,s,b,c,l,g,⟨f₁,f₁.rational _⟩,⟨f₂,f₂.rational _⟩⟩⟩

theorem scheme_faces (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃! J : Finset F.P, OppositionStable d J ∧
      FaceConclusion.{u} red d J (lieAct red x) (lieU red x) ∧
      FaceConclusion.{u} red d J (groupAction red x) (groupU red x) ∧
      ∀ (u : d.UpperIso (G.cupUntwist red.smooth)) (v : d.HeightIso (G.cupUntwist red.smooth)),
        Nonempty (PairedFaceActions red x J u v) := by
  obtain ⟨J,⟨hj,hl,hg⟩,h⟩ := paired_face.{u} red d x
  exact ⟨J,⟨hj,hl,hg,paired_face_actions red x hj hl hg⟩,
    fun J' h' => h J' ⟨h'.1,h'.2.1,h'.2.2.1⟩⟩


end PhaseTwo.Rep
