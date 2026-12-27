import PhaseTwo.ManuscriptChowTensorDim
import PhaseTwo.ManuscriptChowChartMap

/-!
# Geometric integrality and dimension of the product with the quadric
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

open MvPolynomial Algebra.TensorProduct
variable {a b : F} [CharP F 2] {E : Type} [Field E] [Algebra F E]

theorem split_three (E : Type) [Field E] [Algebra F E] [IsAlgClosed E] (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty ((E ⊗[F] Three a b) ≃ₐ[E] MvPolynomial (Fin 3) E) := by
  let e := algebraMap F E
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_pow_nat_eq (e a) (by decide : 0 < 2)
  obtain ⟨β,hβ⟩ := IsAlgClosed.exists_pow_nat_eq (e b) (by decide : 0 < 2)
  have h : α * β ≠ 0 := by
    intro hz
    have he : e (a * b) = 0 := by rw [map_mul,← hα,← hβ,← mul_pow,hz,zero_pow (by decide)]
    exact mul_ne_zero ha hb ((map_eq_zero_iff e e.injective).mp he)
  exact chart_equiv hα hβ (mul_inv_cancel₀ h)

open Algebra

theorem product_dim (A : Type) [CommRing A] [Algebra F A] [IsDomain A] (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDomain (A ⊗[F] Three a b) ∧ trdeg F (A ⊗[F] Three a b) = trdeg F A + 3 := by
  let L := FractionRing A
  let E := AlgebraicClosure L
  let : Algebra.IsAlgebraic A E :=
    (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := L) (C := E)).mpr inferInstance
  have hi : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A L E]
    exact (algebraMap L E).injective.comp (IsFractionRing.injective A L)
  let : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr hi
  obtain ⟨e⟩ := split_three E ha hb
  let : IsDomain (E ⊗[F] Three a b) := Function.Injective.isDomain e e.injective
  obtain ⟨h,h'⟩ := tensor_degree (F := F) (B := Three a b) hi
  refine ⟨h,h'.trans ?_⟩
  rw [← trdeg_add_eq F E (A := E ⊗[F] Three a b),AlgEquiv.trdeg_eq (R := E) (A := E ⊗[F] Three a b) (A' := MvPolynomial (Fin 3) E) e,
    ← trdeg_add_eq F A (A := E),show trdeg A E = 0 from trdeg_eq_zero,add_zero]
  simp

end
end PhaseTwo.ManuscriptChow
