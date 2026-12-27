import PhaseTwo.ManuscriptChowHeight
import CharTwo.SymbolPGLHopf

/-!
# The dimension of a product after algebraic extension of the first factor
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra
open Algebra.TensorProduct
variable [Algebra F A] [Algebra F B]
    {E : Type} [Field E] [Algebra F E] [Algebra A E] [IsScalarTower F A E]

theorem tensor_degree [Algebra.IsAlgebraic A E]
    (hi : Function.Injective (algebraMap A E)) [IsDomain (E ⊗[F] B)] :
    IsDomain (A ⊗[F] B) ∧ trdeg F (A ⊗[F] B) = trdeg F (E ⊗[F] B) := by
  let j : A →ₐ[F] E := IsScalarTower.toAlgHom _ _ _
  let i := Algebra.TensorProduct.map j (AlgHom.id F B)
  have hin : Function.Injective i := PGL2.tensor_injective hi Function.injective_id
  let : IsDomain (A ⊗[F] B) := Function.Injective.isDomain i hin
  refine ⟨inferInstance,?_⟩
  let C := A ⊗[F] B
  let D := E ⊗[F] B
  let : Algebra C D := i.toAlgebra
  let : FaithfulSMul C D := (faithfulSMul_iff_algebraMap_injective C D).mpr hin
  let : IsScalarTower F C D := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  let : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq fun a => by
    change j a ⊗ₜ[F] (1 : B) = i (a ⊗ₜ[F] 1)
    simp only [i,map_tmul,map_one]
  have hci : Function.Injective (algebraMap A C) := by
    intro x y e
    have he := congrArg (algebraMap C D) e
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A E D,IsScalarTower.algebraMap_apply A E D] at he
    exact hi ((algebraMap E D).injective he)
  let : Algebra.IsAlgebraic C D := by
    constructor
    intro x
    induction x using TensorProduct.inductionOn with
    | add _ _ ha hb => exact ha.add hb
    | tmul e b =>
      have h : IsAlgebraic A (algebraMap E D e) :=
        IsAlgebraic.algebraMap (Algebra.IsAlgebraic.isAlgebraic e)
      have hb : IsAlgebraic C ((1 : E) ⊗ₜ[F] b) := by
        have he : algebraMap C D (1 ⊗ₜ[F] b) = (1 : E) ⊗ₜ[F] b := by
          change i _ = _
          simp only [i,map_tmul,map_one,AlgHom.id_apply]
        rw [← he]
        exact isAlgebraic_algebraMap _
      rw [show e ⊗ₜ[F] b = algebraMap E D e * ((1 : E) ⊗ₜ[F] b) by
        change e ⊗ₜ[F] b = (e ⊗ₜ[F] (1 : B))*_
        rw [tmul_mul_tmul,mul_one,one_mul]]
      exact (h.extendScalars hci).mul hb
  rw [← trdeg_add_eq F C (A := D),show trdeg C D = 0 from trdeg_eq_zero,add_zero]

end
end PhaseTwo.ManuscriptChow
