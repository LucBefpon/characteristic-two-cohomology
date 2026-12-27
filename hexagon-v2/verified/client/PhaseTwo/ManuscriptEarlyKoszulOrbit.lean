import PhaseTwo.ManuscriptEarlyKoszulFaceTor

/-! # Corollary 11.2 on Lie orbit closures -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] 
  [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ} {J : Finset F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Orbit PhaseTwo.ManuscriptLate.Generators
open CharTwo.Extension.OrbitGeometry CharTwo.Extension2C.PoincareOrbits
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines

variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {B : Type} [CommRing B] [Algebra K B] {Y : G.AlgebraAction B}
  {H : ℤ → B → Prop} {L : Regular.Grading (algebraMap K B) H}
open AddMonoidAlgebra
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension2C.PoincareAlgebra
open CharTwo.Vertex.Free CharTwo.Extension

variable [CharP K 2]

/-- The internal grading on the actual invariant subring of the closure. -/
abbrev orbitPart (x : Null G) (Z : Subalgebra K (Coord x.property)) (p : ℤ) (z : Z) :=
  imagePart (conePart G) (quotient x.property) p z.val

/-- Both assertions of the corollary on arbitrary Lie orbit closures. The
face is specified by survival of the highest lines. Its freeness means an
isomorphism of additive monoids with finitely supported natural vectors. -/
theorem corollary11_2 (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ J : Finset F.P, OppositionStable d J ∧
      (∀ u : d.UpperIso (G.cupUntwist red.smooth),
        ∀ i : d.Λ, i ∈ survivingWeights u (lieU red x) ↔ i.val ∈ face d J) ∧
      PhaseTwo.ManuscriptLate.Generators.Generated d J x (lieAct red x).lieInvariants ∧
      (FreeFace d J → TorBound K (lieAct red x).lieInvariants
        (orbitPart x (lieAct red x).lieInvariants) (Sums (degrees d J))) := by
  obtain ⟨J,⟨hj,hl,_,u,v,a,hd⟩,_⟩ := PhaseTwo.Rep.scheme_faces_degree.{0} red d x
  refine ⟨J,hj,hl.survives,for_face red x hj hl.survives,?_⟩
  intro hf
  rw [← AlgebraAction.first_eq_lie]
  let := coord_domain red x
  have h : (G.coneAction red.smooth).Equivariant (lieAct red x) (quotient x.property) :=
    (cone_model red.smooth x.property).equiv
  have hs := quotient_surjective x.property
  have ht := closure_homogeneous x.property (PhaseTwo.Rep.scalable red x.property)
  let L := firstGrading red h hs ht (lieU_surj red x)
  have hc : Connected K (firstPart (lieAct red x) (quotient x.property)) := by
    intro z hz
    obtain ⟨c,he⟩ := (locus_standard (quotient x.property) hs ht).connected z.val hz
    exact ⟨c,Subtype.ext he⟩
  have hq (p : ℕ) : L.untwist.part p = Untwist.sub (polynomial red x p) := by
    ext t
    rw [Regular.Grading.mem_part,Untwist.mem_sub,polynomial_iff]
  let r := a.lieRows
  let M : FaceModel d J (firstUntwist (lieAct red x) red.smooth) L.untwist :=
    ⟨r.equiv,r.bottom,r.height,fun p z => by rw [hq];exact hd p z⟩
  exact face_support red L M hc hj hf

end
end PhaseTwo.Manuscript.Koszul
