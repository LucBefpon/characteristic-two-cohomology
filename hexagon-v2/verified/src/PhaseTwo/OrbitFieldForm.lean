import PhaseTwo.OrbitFieldIdeal
import PhaseTwo.OrbitFieldModel
import PhaseTwo.HeightRational

/-!
# Geometric presentations of rational closed subschemes

The marked point and its orbit need only exist after scalar extension.
The quotient itself is defined by the given ideal over K.
-/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hx : FieldTest.Compatible h X Y)
variable {D : Type} [CommRing D] [Algebra L D] {Z : (G.extendField L).AlgebraAction D}
    {I : Ideal B} {π : C →ₐ[L] D}

structure Presentation (X : G.AlgebraAction B) (Y : (G.extendField L).AlgebraAction C)
    (j : B →+* C) (I : Ideal B) (Z : (G.extendField L).AlgebraAction D) (π : C →ₐ[L] D) : Prop where
  scalar : Scalar.Extends K L j
  compatible : FieldTest.Compatible scalar X Y
  onto : Function.Surjective π
  equiv : Y.Equivariant Z π
  kernel : I.map j = RingHom.ker π.toRingHom

namespace Presentation
variable (w : Presentation X Y j I Z π)

def base : (B ⧸ I) →+* D :=
  Ideal.Quotient.lift I (π.toRingHom.comp j) (fun b hb => by
    have e := Ideal.mem_map_of_mem j hb
    rw [w.kernel] at e
    exact e)

abbrev restriction (K : Type) [Field K] [Algebra K B] (I : Ideal B) :=
  Ideal.Quotient.mkₐ K I

theorem base_res (b : B) : w.base (restriction K I b) = π (j b) := rfl

theorem scalar_quotient : Scalar.Extends K L w.base := by
  apply w.scalar.quotient (restriction K I) π (Ideal.Quotient.mkₐ_surjective _ _) w.onto
    (fun _ => rfl)
  intro u c hc
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply w.scalar.part_mem
  rw [w.kernel]
  exact hc

include w in
theorem exists_action :
    ∃ V : G.AlgebraAction (B ⧸ I), X.Equivariant V (restriction K I) := by
  apply AlgebraAction.exists_of_surjective _ _ (Ideal.Quotient.mkₐ_surjective _ _)
  intro u b hb
  apply w.scalar_quotient.injective
  rw [base_res,map_zero,← HeightField.upper_action w.scalar
    (w.scalar.coaction_of_point X Y w.compatible),← Equivariant.on_rep w.equiv,
    ← w.base_res,hb,map_zero,map_zero]

def action : G.AlgebraAction (B ⧸ I) := w.exists_action.choose

theorem equivariant : X.Equivariant w.action (restriction K I) := w.exists_action.choose_spec

end Presentation
end
end PhaseTwo.OrbitField
