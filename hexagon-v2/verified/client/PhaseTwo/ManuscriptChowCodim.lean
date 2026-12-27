import PhaseTwo.ManuscriptChowExpected

/-!
# Chow groups in dimension zero and codimension three agree on the threefold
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

open Algebra Cardinal

theorem dimension_three [CharP F 2] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    trdeg F (Three a b) = 3 := by
  have h := (product_dim F ha hb).2
  rw [(Algebra.TensorProduct.lid F (Three a b)).trdeg_eq,
    show trdeg F F = 0 from trdeg_eq_zero,zero_add] at h
  exact h

theorem codim_zero [Algebra F A] [Algebra.FiniteType F A] (h : trdeg F A = 3) :
    codimThree F A = zeroBounds F A := by
  have hb (I : Ideal A) : (codimThree F A).bound I ↔ (zeroBounds F A).bound I := by
    change (I = ⊤ ∨ trdeg F (A ⧸ I) + 3 ≤ trdeg F A) ↔ Module.Finite F (A ⧸ I)
    rw [h]
    constructor
    · rintro (rfl|hI)
      · let : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
        infer_instance
      have he : trdeg F (A ⧸ I) = 0 := by
        by_contra hn
        have hv : (1 : Cardinal.{0}) + 3 ≤ 3 :=
          (add_le_add_left (Cardinal.one_le_iff_ne_zero.mpr hn) _).trans hI
        exact (show ¬(1 : ℕ)+3 ≤ 3 by decide) (by exact_mod_cast hv)
      let : Algebra.IsAlgebraic F (A ⧸ I) := trdeg_eq_zero_iff.mp he
      exact Algebra.IsIntegral.finite
    intro hf
    right
    rw [show trdeg F (A ⧸ I) = 0 from trdeg_eq_zero,zero_add]
  have hl (I : Ideal A) : (codimThree F A).lower I ↔ (zeroBounds F A).lower I := by
    change (I = ⊤ ∨ trdeg F (A ⧸ I) + 3 < trdeg F A) ↔ I = ⊤
    rw [h,or_iff_left (not_lt.mpr (self_le_add_left _ _))]
  exact congrArg₂ Bounds.mk (funext fun I => propext (hb I)) (funext fun I => propext (hl I))

theorem codim_three [CharP F 2] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    codimThree F (Three a b) = zeroBounds F (Three a b) :=
  codim_zero (A := Three a b) (dimension_three ha hb)

end
end PhaseTwo.ManuscriptChow
