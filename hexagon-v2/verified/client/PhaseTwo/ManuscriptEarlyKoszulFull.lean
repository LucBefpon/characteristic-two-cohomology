import PhaseTwo.ManuscriptEarlyKoszulOrbit

/-! # The cone cohomology ring is the full face -/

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

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem full_surjective (d : F.Data) :
    Function.Surjective (faceIncl d ∅) := by
  intro y
  refine ⟨faceProj d ∅ (Finset.empty_subset _) y,?_⟩
  apply Indexed.ext
  intro i
  let j : face d ∅ := ⟨i.val,i.property,by simp⟩
  change _ = y.val.coeff (faceToΛ d ∅ j)
  exact faceIncl_coeff_mem d ∅ _ j

theorem full_model (red : G.Reductive) (d : F.Data) :
    Nonempty (FaceModel d ∅ (G.cupUntwist red.smooth) G.internalGrading.untwist) := by
  obtain ⟨v,hv⟩ := (CharTwo.theoremB K G red F d).cohomological
  let e := AlgEquiv.ofBijective (faceIncl d ∅) ⟨faceIncl_injective d ∅,full_surjective d⟩
  let f := v.equiv.trans e.symm
  have he (z : d.GrW (G.cupUntwist red.smooth)) : faceIncl d ∅ (f z) = v.equiv z :=
    e.apply_symm_apply _
  refine ⟨⟨f,v.bottom,?_,?_⟩⟩
  · intro m z
    rw [← faceIncl_height,he]
    exact v.height m z
  intro p z
  change faceDegreePart d ∅ p (f z) ↔
    d.inducedPiece (G.cupUntwist red.smooth) (G.untwistGrading.part p) z
  rw [← faceIncl_degree,he,G.untwistGrading_nat]
  exact hv p z

theorem cup_connected (red : G.Reductive) : Connected K (fun p x => x ∈ G.cupDegree p) := by
  let _ := ((CharTwo.theoremA K).at_group G red).cohomology_ring.domain
  have hi : Function.Injective G.evalH := G.evalH_injective_iff.mpr inferInstance
  intro x hx
  have h := (evalH_graded_iff_conePart G hi 0 x).mp hx
  obtain ⟨c,hc⟩ := (standardGraded_cone G).connected _ h
  refine ⟨c,hi ?_⟩
  rw [AlgHom.commutes,hc]

end
end PhaseTwo.Manuscript.Koszul
