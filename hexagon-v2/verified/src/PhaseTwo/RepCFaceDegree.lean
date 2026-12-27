import PhaseTwo.RepCFacePair
import PhaseTwo.RepCFaceInternal
import PhaseTwo.COrderDegree

/-!
# The polynomial degree of a surviving section

Choose the degree-compatible ambient comparison of Theorem B. The same
rational face diagram then assigns degree d(λ) to the surviving summand
of highest weight λ. Degree on the Lie closure means ordinary polynomial
degree in the ambient Lie algebra.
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

open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension2C.PoincareAlgebra CharTwo.Extension2C.PoincareOrbits

variable {red : G.Reductive} {x : Null G}
    {u : d.UpperIso (G.cupUntwist red.smooth)} {v : d.HeightIso (G.cupUntwist red.smooth)}

theorem lie_face_degree (a : PairedFaceActions red x J u v)
    (hl : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hv : ∀ (q : ℕ) z, v.equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.cupUntwist red.smooth) (Untwist.sub (G.Hq q)) z)
    (q : ℕ) (z : d.GrW (firstUntwist (lieAct red x) red.smooth)) :
    faceDegreePart d J q (a.lieRows.equiv z) ↔
      d.inducedPiece (firstUntwist (lieAct red x) red.smooth) (Untwist.sub (polynomial red x q)) z := by
  have h : (G.coneAction red.smooth).Equivariant (lieAct red x) (quotient x.property) :=
    (cone_model red.smooth x.property).equiv
  let L := firstGrading red h (quotient_surjective x.property)
    (closure_homogeneous x.property (scalable red x.property)) (lieU_surj red x)
  have hc : ∀ (q : ℕ) z, v.equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.cupUntwist red.smooth) (G.untwistGrading.part q) z := by
    intro j t
    rw [G.untwistGrading_nat]
    exact hv j t
  have hq : L.untwist.part q = Untwist.sub (polynomial red x q) := by
    ext t
    rw [Regular.Grading.mem_part,Untwist.mem_sub,polynomial_iff]
  rw [← hq]
  exact face_internal a.lie (hl.projection u v).strict_W G.untwistGrading L.untwist
    (untwistGrading_stable red.smooth)
    (fun j t ht => restrictCup_pure h red j t.val ht) hc q z

theorem scheme_faces_degree (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃! J : Finset F.P, OppositionStable d J ∧
      FaceConclusion.{u} red d J (lieAct red x) (lieU red x) ∧
      FaceConclusion.{u} red d J (groupAction red x) (groupU red x) ∧
      ∃ (u : d.UpperIso (G.cupUntwist red.smooth)) (v : d.HeightIso (G.cupUntwist red.smooth))
        (a : PairedFaceActions red x J u v),
        ∀ (q : ℕ) (z : d.GrW (firstUntwist (lieAct red x) red.smooth)),
          faceDegreePart d J q (a.lieRows.equiv z) ↔
            d.inducedPiece (firstUntwist (lieAct red x) red.smooth)
              (Untwist.sub (polynomial red x q)) z := by
  obtain ⟨J,⟨hj,hl,hg⟩,hu⟩ := paired_face.{u} red d x
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v,hv⟩ := (CharTwo.theoremB K G red F d).cohomological
  obtain ⟨a⟩ := paired_face_actions red x hj hl hg u v
  exact ⟨J,⟨hj,hl,hg,u,v,a,lie_face_degree a hl hv⟩,
    fun J' h' => hu J' ⟨h'.1,h'.2.1,h'.2.2.1⟩⟩


end PhaseTwo.Rep
