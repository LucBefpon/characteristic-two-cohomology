import PhaseTwo.UpperFieldGround
import PhaseTwo.HeightKernelScalar
import CharTwo.BaseAction

/-! # Exact base change of the contracting subgroup ideal -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {σ : (splitTorus K r).Hom G} {T : (G.extendField L).Torus r}
    (hτ : ∀ t, (σ.scalarExtension L).point (squared K t) = T.τ (t * t))

include hτ

theorem ground_scalar (η : Lattice r) :
    (groundIdeal σ η).map (Scalar.incl K L A) = positiveIdeal T η := by
  let h := Scalar.Extends.original K L A
  have he := HeightKernel.along_scalar h (G.scalar_conjugation L) σ
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro a ⟨i,ha,hi,hε⟩
    refine Ideal.subset_span (show Scalar.incl K L A a ∈ _ from
      ⟨i,(geometric_eigen hτ i _).mpr ?_,hi,?_⟩)
    · unfold Weight at ha
      rw [he,ha,Scalar.Extends.coactionMap_tmul]
    rw [Scalar.incl_apply,G.extendField_ε,hε,map_zero]
  refine Ideal.span_le.mpr ?_
  rintro x ⟨i,hx,hi,hε⟩
  refine (h.mem_map x).mpr fun u => Ideal.subset_span
    ⟨i,eigen_part h he ((geometric_eigen hτ i x).mp hx) u,hi,?_⟩
  have hε' := HeightGraded.part_linear h (Scalar.Extends.field K L)
    G.ε.toLinearMap (G.extendField L).ε.toLinearMap (G.extendField_ε L) u x
  change G.ε (h.part u x) = _ at hε'
  rw [hε',AlgHom.toLinearMap_apply,hε,map_zero]

theorem ground_hull [Algebra.FiniteType K A] (s : G.Smooth) (η : Lattice r) :
    (groundIdeal σ η).map (Scalar.incl K L A) = Hull.ideal (T.rising η) :=
  (ground_scalar hτ η).trans (positive_hull T η (s.extendField L))

end PhaseTwo.UpperField
