import PhaseTwo.ManuscriptEarlyKoszulWeights
import PhaseTwo.ManuscriptEarlyKoszulEmbed

/-! # The height and internal parts of a comparison with a face algebra -/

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

structure FaceModel (d : F.Data) (J : Finset F.P) (Y : G.AlgebraAction B)
    (L : Regular.Grading (algebraMap K B) H) where
  equiv : d.GrW Y ≃ₐ[K] cartanFace d J
  bottom : (d.heightFiltration Y).space (-1) = ⊥
  height : ∀ m z, faceHeightPart d J m (equiv z) ↔ z ∈ (d.heightFiltration Y).grade m
  degree : ∀ (p : ℕ) z, faceDegreePart d J p (equiv z) ↔ d.inducedPiece Y (L.part p) z

namespace FaceModel
variable (M : FaceModel d J Y L)

omit [Algebra.FiniteType K A] in
theorem pure {m p : ℤ} (x : (d.heightFiltration Y).space m) (hx : H p x.val) :
    faceDegreePart d J p (M.equiv ((d.heightFiltration Y).term m x)) := by
  by_cases hp : 0 ≤ p
  · lift p to ℕ using hp
    rw [M.degree]
    intro j
    by_cases h : j = m
    · subst j
      refine ⟨x.val,x.property,hx,?_⟩
      rw [Increasing.component_term]
      rfl
    refine ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,?_⟩
    rw [Increasing.component_other _ h]
    exact map_zero ((d.heightFiltration Y).term j)
  have h : x = 0 := Subtype.ext (L.positive (lt_of_not_ge hp) hx)
  rw [h,map_zero,map_zero]
  exact Submodule.zero_mem (cartanFacePiece d J d.degree p)

omit [Algebra.FiniteType K A] in
theorem lift (i : face d J) (x : (cartanFaceFamily d J).space i) :
    ∃ b : (d.heightFiltration Y).space (d.height i.val), H (d.degree i.val) b.val ∧
      M.equiv ((d.heightFiltration Y).term _ b) = (cartanFaceFamily d J).incl i x := by
  let y := (cartanFaceFamily d J).incl i x
  let z := M.equiv.symm y
  have hz : M.equiv z = y := M.equiv.apply_symm_apply _
  have ht : z ∈ (d.heightFiltration Y).grade (d.height i.val) := by
    rw [← M.height,hz]
    exact single_part i x _
  have he := Int.toNat_of_nonneg (show 0 ≤ d.degree i.val from d.degree_nonneg (faceToΛ d J i))
  have hg : d.inducedPiece Y (L.part (d.degree i.val).toNat) z := by
    rw [← M.degree,hz,he]
    exact single_part i x _
  obtain ⟨b,hb,hq,hb'⟩ := hg (d.height i.val)
  obtain ⟨a,ha⟩ := ht
  rw [Regular.Grading.mem_part,he] at hq
  refine ⟨⟨b,hb⟩,hq,?_⟩
  change M.equiv (d.leading Y _ b hb) = y
  rw [hb',← ha,Increasing.component_term,ha,hz]

end FaceModel

end
end PhaseTwo.Manuscript.Koszul
