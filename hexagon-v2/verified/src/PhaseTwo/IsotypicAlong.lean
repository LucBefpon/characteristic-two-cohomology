import PhaseTwo.IsotypicChange
import PhaseTwo.FrobeniusActionStable
import PhaseTwo.HeightKernelScalar

/-! # Base change of restricted rational representations of the relative twist -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open HeightKernel HeightField FrobeniusAction
variable {K E A B C D : Type} [Field K] [Field E] [Algebra K E] [CharP K 2] [CharP E 2]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing D] [Algebra E D] {G : AffineGroup K A} {H : AffineGroup K B}
    {f : C →+* D}

theorem factor_along (ι : H.Hom G) {X : G.AlgebraAction C} {U : G.frobeniusTwist.AlgebraAction C}
    (h : X.Over U G.relativeFrobenius (AlgHom.id K C)) :
    (X.alongHom ι).Over (U.alongHom ι.frobeniusTwist) H.relativeFrobenius (AlgHom.id K C) := by
  apply AlgebraAction.over_action.mpr
  intro u x
  rw [AlgHom.id_apply,AlgHom.id_apply,AlgebraAction.alongHom_action,AlgebraAction.alongHom_action,
    dual_square,dual_action h]

variable [Algebra.FiniteType K B]
    {X : G.AlgebraAction C} {U : G.frobeniusTwist.AlgebraAction C}
    {Y : (G.extendField E).AlgebraAction D} {V : (G.extendField E).frobeniusTwist.AlgebraAction D}

theorem changed_along (redH : H.Reductive) (ι : H.Hom G) (h : Scalar.Extends K E f)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K C))
    (hy : Y.Over V (G.extendField E).relativeFrobenius (AlgHom.id E D))
    (he : ∀ x, Y.ρ (f x) = h.coactionMap A (X.ρ x)) (x : C) :
    (V.alongHom (ι.scalarExtension E).frobeniusTwist).ρ (f x) =
      FrobeniusAction.change (G := H) redH.smooth h ((U.alongHom ι.frobeniusTwist).ρ x) :=
  (change_iff (G := H) redH.smooth h (factor_along ι hx)
    (factor_along (ι.scalarExtension E) hy)).mpr (along_scalar h he ι) x
end
end PhaseTwo.Isotypic
