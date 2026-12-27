import PhaseTwo.OrbitFieldGradedLocalComparison

/-! # Transporting the geometric comparison to the literal tensor products -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open OrbitFieldLength
variable {C D : Type} [CommRing C] [Algebra L C] [CommRing D] [Algebra L D]
    {i : A →+* C} (h : Scalar.Extends K L i) (p : A →ₐ[K] K)
    {j : B →+* D} (k : Scalar.Extends K L j) (q : B →ₐ[K] K)
    (v : Tangent (RingHom.ker (lift h p)) →ₐ[L] Tangent (RingHom.ker (lift k q)))

def transport : L ⊗[K] Tangent (RingHom.ker p) →ₐ[L] L ⊗[K] Tangent (RingHom.ker q) :=
  (gradedEquiv k q).symm.toAlgHom.comp (v.comp (gradedEquiv h p).toAlgHom)

theorem transport_apply (x : L ⊗[K] Tangent (RingHom.ker p)) :
    gradedEquiv k q (transport h p k q v x) = v (gradedEquiv h p x) :=
  (gradedEquiv k q).apply_symm_apply _

theorem comparison (hv : Cone.Comparison v) (hl : Function.Bijective (hv.onPiece 1)) :
    Comparison (transport h p k q v) := by
  refine ⟨(gradedEquiv k q).symm.surjective.comp
    (hv.surjective.comp (gradedEquiv h p).surjective),?_,?_,?_,?_⟩
  · have := hv.reduced
    exact isReduced_of_injective (gradedEquiv k q).toRingEquiv (gradedEquiv k q).injective
  · intro x hx
    apply (gradedEquiv h p).injective
    rw [map_pow,map_zero]
    apply hv.kernel
    rw [← transport_apply,hx,map_zero]
  · intro r
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      apply (gradedEquiv_piece k q _ _).mp
      rw [transport_apply]
      exact hv.graded ((gradedEquiv_piece h p _ _).mpr hx)
    intro hy
    obtain ⟨a,ha,he⟩ := hv.graded.onto hv.surjective ((gradedEquiv_piece k q _ _).mpr hy)
    obtain ⟨x,rfl⟩ := (gradedEquiv h p).surjective a
    exact ⟨x,(gradedEquiv_piece h p _ _).mp ha,(gradedEquiv k q).injective
      ((transport_apply h p k q v x).trans he)⟩
  intro x hx y hy he
  apply (gradedEquiv h p).injective
  exact congrArg Subtype.val (hl.1
    (a₁ := ⟨_,(gradedEquiv_piece h p _ _).mpr hx⟩)
    (a₂ := ⟨_,(gradedEquiv_piece h p _ _).mpr hy⟩)
    (Subtype.ext (by change v (gradedEquiv h p x) = v (gradedEquiv h p y)
                     rw [← transport_apply,← transport_apply,he])))

end
end PhaseTwo.OrbitFieldGradedLocal
