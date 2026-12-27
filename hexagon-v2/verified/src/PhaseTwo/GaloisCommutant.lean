import PhaseTwo.GaloisCommutantRestriction

/-! # The rational commutant as a product of finite separable fields

Each label field is intrinsic as the algebra of restrictions of commutant
operators to its orbit summand. Representatives choose coordinates on that product.
-/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable [FiniteDimensional K E]
variable [IsGalois K E] {C : Subalgebra K (Module.End K R)} (hC : s.Commutant C)
open scoped Classical
include hC

def fieldEquiv : C ≃ₐ[K] (∀ a : s.Index, s.field (s.choose a)) :=
  (s.commutantEquiv hC).trans s.labelEquiv

theorem fieldEquiv_apply (T : C) (a : s.Index) :
    s.fieldEquiv hC T a = s.evaluation hC (s.choose a) T := rfl

theorem fieldEquiv_projection (a b : s.Index) :
    s.fieldEquiv hC ⟨s.projection a,s.projection_mem hC a⟩ b =
      if b = a then 1 else 0 := by
  rw [s.fieldEquiv_apply,s.evaluation_projection,s.index_choose]

theorem fieldEquiv_eq_iff (a : s.Index) (T U : C) :
    s.fieldEquiv hC T a = s.fieldEquiv hC U a ↔
      T.val.comp (s.projection a) = U.val.comp (s.projection a) := by
  rw [s.fieldEquiv_apply,s.fieldEquiv_apply,s.evaluation_eq_iff,s.index_choose]

omit hC in
theorem index_degree (a : s.Index) : Module.finrank K (s.field (s.choose a)) = a.val.card := by
  rw [s.field_degree,show s.orbit (s.choose a) = a.val from congrArg Subtype.val (s.index_choose a)]

omit hC [FiniteDimensional K E] in
theorem field_separable (i : I) : Algebra.IsSeparable K (s.field i) := by infer_instance

end
end PhaseTwo.GaloisBlock.System
