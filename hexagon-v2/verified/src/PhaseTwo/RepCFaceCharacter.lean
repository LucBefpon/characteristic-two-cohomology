import PhaseTwo.RepCFaceDegree
import PhaseTwo.RepCFaceHomogeneous
import PhaseTwo.RepCFaceMultiplicity

/-!
# The character formula on Lie orbit closures

The graded pieces are defined by homogeneous polynomials on the Lie closure.
Both sides use the torus functor on arbitrary algebras, including nonreduced
test algebras. The finite sum runs over precisely the surviving weights.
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

open CharTwo.Extension2C.PoincareOrbits

structure SchemeFaceCharacter (red : G.Reductive) (d : F.Data) (x : Null G)
    (J : Finset F.P) : Prop where
  finite : ∀ q : ℕ, Module.Finite K (Untwist.sub (polynomial red x q))
  formula : ∀ q : ℕ, ∃ I : Finset (FaceData.face d J),
    (∀ i, i ∈ I ↔ d.degree i.val = q) ∧
    ∀ μ : F.P, Module.finrank K (Untwist.sub (polynomial red x q) ⊓
        d.schemeWeight (firstUntwist (lieAct red x) red.smooth).rep μ : Submodule K _) =
      ∑ i ∈ I, Module.finrank K (d.schemeWeight
        (Induced.rep (G.separating_of_smooth red.smooth) d.weights i.val) μ)

theorem face_character (red : G.Reductive) (x : Null G) (hj : OppositionStable d J)
    (l : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (g : FaceConclusion.{u} red d J (groupAction red x) (groupU red x)) :
    SchemeFaceCharacter red d x J := by
  have h : (G.coneAction red.smooth).Equivariant (lieAct red x) (quotient x.property) :=
    (cone_model red.smooth x.property).equiv
  let M := (firstGrading red h (quotient_surjective x.property)
    (closure_homogeneous x.property (scalable red x.property)) (lieU_surj red x)).untwist
  have hq (q : ℕ) : M.part q = Untwist.sub (polynomial red x q) := by
    ext t
    rw [Regular.Grading.mem_part,Untwist.mem_sub,polynomial_iff]
  have hs := lieU_surj red x
  have hc := (CharTwo.theoremB K G red F d).character
  constructor
  · intro q
    let := hc.finite_degree q
    let f : Untwist.sub (G.Hq q) →ₗ[K] Untwist.sub (polynomial red x q) :=
      ((lieU red x).toLinearMap.comp (Untwist.sub (G.Hq q)).subtype).codRestrict _ fun z => by
        rw [← hq]
        have hz : z.val ∈ G.untwistGrading.part q := by
          rw [G.untwistGrading_nat]
          exact z.property
        exact restrictCup_pure h red q z.val.val hz
    apply Module.Finite.of_surjective f
    intro y
    obtain ⟨z,hz⟩ := hs y.val
    have hp : G.untwistGrading.proj q z ∈ Untwist.sub (G.Hq q) := by
      rw [← G.untwistGrading_nat]
      exact G.untwistGrading.homogeneous q z
    refine ⟨⟨_,hp⟩,Subtype.ext ?_⟩
    have hy : y.val ∈ M.part q := by
      rw [hq]
      exact y.property
    exact (proj_map G.untwistGrading (lieU red x) M
      (fun j t ht => restrictCup_pure h red j t.val ht) q z).symm.trans
      ((congrArg (M.proj q) hz).trans (M.fixed hy))
  intro q
  let I := (faceCharDegree_finite d J red q).toFinset
  have hi (i : FaceData.face d J) : i ∈ I ↔ d.degree i.val = (q : ℤ) := by
    rw [Set.Finite.mem_toFinset]
    change faceCharDegree d J i = q ↔ d.degree i.val = (q : ℤ)
    rw [← faceCharDegree_eq d J red i]
    exact (Nat.cast_inj (R := ℤ)).symm
  refine ⟨I,hi,fun μ => ?_⟩
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v,hv⟩ := (CharTwo.theoremB K G red F d).cohomological
  obtain ⟨a⟩ := paired_face_actions red x hj l g u v
  have hd (j : ℕ) z : faceDegreePart d J j (a.lieRows.equiv z) ↔
      d.inducedPiece (firstUntwist (lieAct red x) red.smooth) (M.part j) z := by
    rw [hq]
    exact lie_face_degree a l hv j z
  obtain ⟨e⟩ := joint_equiv a.lieRows a.lie.height a.lie.comparison M hd q μ
    (fun t _ => graded_image_stable G.untwistGrading M (lieU_equiv red x) hs
      (fun j z hz => restrictCup_pure h red j z.val hz) (untwistGrading_stable red.smooth) q t)
  rw [← hq,d.schemeWeight_eq]
  exact e.finrank_eq.symm.trans (face_joint_rank (G.separating_of_smooth red.smooth)
    a.retract.face.translates I hi hc.finite_sections μ)

theorem scheme_face_character (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃! J : Finset F.P, OppositionStable d J ∧
      FaceConclusion.{u} red d J (lieAct red x) (lieU red x) ∧
      FaceConclusion.{u} red d J (groupAction red x) (groupU red x) ∧
      SchemeFaceCharacter red d x J := by
  obtain ⟨J,⟨hj,hl,hg⟩,hu⟩ := paired_face.{u} red d x
  exact ⟨J,⟨hj,hl,hg,face_character red x hj hl hg⟩,fun J' h' => hu J' ⟨h'.1,h'.2.1,h'.2.2.1⟩⟩


end PhaseTwo.Rep
