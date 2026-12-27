import PhaseTwo.ManuscriptEarlyKoszulFaceFiltered

/-! # The Tor bound on the original algebra before inverse twist -/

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

variable [CharP K 2] [Nontrivial B]
open CharTwo.Vertex.Free

/-- Inverse scalar twist changes neither the augmented ring nor the reduced
complex. We use the augmentation of the original graded K-algebra. -/
theorem face_support (red : G.Reductive) (L : Regular.Grading (algebraMap K B) H)
    {U : G.AlgebraAction (Untwist K B)} (M : FaceModel d J U L.untwist)
    (hc : Connected K H) (hj : OppositionStable d J) (hf : FreeFace d J) :
    TorBound K B H (Sums (degrees d J)) := by
  obtain ⟨I,⟨e⟩⟩ := hf
  let q := d.orderSectionData red
  let := finite_basis q.expansion hj e
  let := Fintype.ofFinite I
  let C := coordinates e
  let Dg := M.filtered C q
  obtain ⟨ε,he⟩ := augmentation L hc
  refine ⟨L,ε,he,?_⟩
  have hε (x : Untwist K B) : ε x.val = 0 ↔ Dg.grading.proj 0 x = 0 := by
    change ε x.val = 0 ↔ L.proj 0 x.val = 0
    rw [← he]
    exact ⟨fun h => (congrArg (algebraMap K B) h).trans (map_zero _),
      fun h => (algebraMap K B).injective (h.trans (map_zero _).symm)⟩
  exact Dg.support (multisection_next red (seriesOf q C.weight C.dominant))
    ε.toRingHom hε _ C.sums

end
end PhaseTwo.Manuscript.Koszul
