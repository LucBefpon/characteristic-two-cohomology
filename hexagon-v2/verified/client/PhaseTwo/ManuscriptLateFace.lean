import PhaseTwo.ManuscriptProduct
import PhaseTwo.OrbitFace
import ExtensionA204.OrbitAndOrdinary

/-! # Corollary 11.2, generators of the algebra on a face

Surjectivity of multiplication of induced sections implies generation
of each face algebra by its indecomposable weights. We use the actual
dominant weights in the face and the manuscript's degree function.
-/
namespace PhaseTwo.ManuscriptLate.Generators
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Vertex CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Orbit
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {J : Finset F.P} {a b : F.P}

/-- The generator degrees attached to the face, in the original grading. -/
def degrees (d : F.Data) (J : Finset F.P) : Set ℕ :=
  {q | ∃ i : face d J, Indecomposable (⊤ : AddSubmonoid (face d J)) i ∧ d.degree i.val = q}

theorem sections (red : G.Reductive) (ha : d.Dominant a) (hb : d.Dominant b) :
    d.nabla (a+b) ≤ Submodule.span K
      {z | ∃ x ∈ d.nabla a, ∃ y ∈ d.nabla b, x*y = z} := by
  intro z hz
  obtain ⟨f,hf⟩ := hz.1
  have h : f ∈ d.inducedSpace (a+b) := d.mem_inducedSpace.mpr (hf.symm ▸ hz)
  rw [← ManuscriptProduct.multiplication red d ha hb] at h
  rw [← hf]
  refine Submodule.mul_induction_on h ?_ ?_
  · intro u hu v hv
    exact Submodule.subset_span ⟨_,d.mem_inducedSpace.mp hu,_,d.mem_inducedSpace.mp hv,
      (map_mul G.regular u v).symm⟩
  intro x y hx hy
  rw [map_add]
  exact Submodule.add_mem _ hx hy

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem single_part (i : face d J) (x : (cartanFaceFamily d J).space i)
    (f : F.P → ℤ) :
    (cartanFaceFamily d J).incl i x ∈ cartanFacePiece d J f (f i.val) := by
  intro j hj
  change (AddMonoidAlgebra.single i x.val).coeff j = 0
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne (show j ≠ i from
    fun e => hj (by rw [e]))]

theorem constants (red : G.Reductive) (d : F.Data) (J : Finset F.P)
    (x : G.Point K → K) (hx : x ∈ (cartanFaceFamily d J).space 0) :
    ∃ c : K, x = algebraMap K (G.Point K → K) c := by
  let E := cartanFaceFamily d J
  have ht : faceHeightPart d J 0 (E.incl 0 ⟨x,hx⟩) := by
    simpa only [AddSubmonoid.coe_zero,d.height_zero] using
      single_part (d := d) (J := J) 0 ⟨x,hx⟩ d.height
  obtain ⟨c,hc⟩ := faceHeight_connected d J red _ ht
  change algebraMap K E.sums c = E.incl 0 ⟨x,hx⟩ at hc
  rw [Algebra.algebraMap_eq_smul_one,← E.incl_unit,← map_smul] at hc
  have he := congrArg (E.component 0) hc
  rw [E.component_incl,E.component_incl] at he
  refine ⟨c,?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact congrArg Subtype.val he.symm

theorem face_generators (red : G.Reductive) (d : F.Data) (J : Finset F.P) :
    Algebra.adjoin K {z : cartanFace d J | ∃ (i : face d J) (x : (cartanFaceFamily d J).space i),
      Indecomposable (⊤ : AddSubmonoid (face d J)) i ∧ z = (cartanFaceFamily d J).incl i x} =
      ⊤ := by
  let n := fun i : face d J => (d.degree i.val).toNat
  have hpos (i : face d J) : 0 ≤ d.degree i.val := d.degree_nonneg (faceToΛ d J i)
  apply cor_generators_monoid_graded (cartanFaceFamily d J) n
  · intro a b
    simp only [n,AddSubmonoid.coe_add,d.degree_add]
    have := hpos a
    have := hpos b
    omega
  · intro i
    obtain ⟨_,_,he,_⟩ := reductive_root_hypotheses d red
    have h := he.degree_eq_zero (i := faceToΛ d J i)
    rw [show (faceToΛ d J i).val = i.val from rfl,
      show faceToΛ d J i = 0 ↔ i = 0 by
        rw [← map_zero (faceToΛ d J), (faceToΛ_injective d J).eq_iff]] at h
    rw [← h]
    unfold n
    have := hpos i
    omega
  · exact constants red d J
  intro a b
  exact sections red a.property.1.2 b.property.1.2

end
end PhaseTwo.ManuscriptLate.Generators
