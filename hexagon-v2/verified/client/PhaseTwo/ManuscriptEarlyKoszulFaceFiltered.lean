import PhaseTwo.ManuscriptEarlyKoszulFaceParts

/-! # Filtered deformation from the two graded comparisons -/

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

namespace FaceModel
variable [Fintype I] (M : FaceModel d J Y L) (C : Coordinates d J I)
  (q : d.SectionData)

def filtered : Filtered (ringOf q C.weight) B H where
  grading := L
  W := d.heightFiltration Y
  bottom := M.bottom
  h := C.ht
  degree := C.deg
  hpos := C.nonneg
  positive := C.positive q.expansion
  image := (C.embed q.separates).comp M.equiv.toAlgHom
  inj := (C.embed_inj q.separates).comp M.equiv.injective
  mem := by
    intro z a
    change (C.embed q.separates (M.equiv z)).coeff a ∈ _
    by_cases h : (C.embed q.separates (M.equiv z)).coeff a = 0
    · rw [h];exact Submodule.zero_mem _
    obtain ⟨i,rfl,_⟩ := C.support_code q.separates _ _ h
    rw [(seriesOf q C.weight C.dominant).piece (C.pos i)]
    change _ ∈ d.inducedSpace (C.weight (C.code i))
    rw [C.weight_code,d.mem_inducedSpace,C.coeff]
    exact (M.equiv z).property i
  height := by
    intro m z hz a ha
    obtain ⟨i,rfl,hi⟩ := C.support_code q.separates (M.equiv z) _ ha
    rw [C.ht_code]
    exact Classical.byContradiction fun hn => hi ((M.height m z).mpr hz i hn)
  internal := by
    intro m p x hx a ha
    obtain ⟨i,rfl,hi⟩ := C.support_code q.separates
      (M.equiv ((d.heightFiltration Y).term m x)) _ ha
    rw [C.deg_code]
    exact Classical.byContradiction fun hn => hi (M.pure x hx i hn)
  lift := by
    intro a u hu
    by_cases hn : u = 0
    · refine ⟨0,?_,?_⟩
      · exact Submodule.zero_mem (L.part _)
      rw [map_zero,map_zero,hn,single_zero]
    obtain ⟨i,rfl⟩ := C.surj a ((ringOf q C.weight).pos hu hn)
    have h := (seriesOf q C.weight C.dominant).mem hu
    change u ∈ d.inducedSpace (C.weight (C.code i)) at h
    rw [C.weight_code] at h
    let x : (cartanFaceFamily d J).space i := ⟨G.regular u,d.mem_inducedSpace.mp h⟩
    obtain ⟨b,hb,he⟩ := M.lift i x
    rw [C.ht_code,C.deg_code]
    refine ⟨b,hb,?_⟩
    change C.embed q.separates (M.equiv _) = _
    rw [he,C.embed_incl]
    exact congrArg (single (C.code i))
      ((regular_injective q.separates) (Coordinates.scalar_incl q.separates i x))

end FaceModel

end
end PhaseTwo.Manuscript.Koszul
