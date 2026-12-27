import PhaseTwo.ManuscriptSpringerPoints

/-!
# Projection of scalar coefficients and separation by rational points
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Descent
open CharTwo.AffineGroup.Point Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

def inc (D : IntermediateField K L) (A : Type) [CommRing A] [Algebra K A] :
    D ⊗[K] A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.map D.val (AlgHom.id K A)

theorem inc_tmul (c : D) (a : A) : inc D A (c ⊗ₜ[K] a) = (c:L) ⊗ₜ[K] a := rfl

def project (ℓ : L →ₗ[D] D) : L ⊗[K] A →ₗ[K] D ⊗[K] A :=
  (ℓ.restrictScalars K).rTensor A

theorem project_tmul (ℓ : L →ₗ[D] D) (c : L) (a : A) :
    project ℓ (c ⊗ₜ[K] a) = (ℓ c) ⊗ₜ[K] a := rfl

theorem project_inc (ℓ : L →ₗ[D] D) (h : ℓ 1 = 1) (z : D ⊗[K] A) :
    project ℓ (inc D A z) = z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul c a =>
    have hc : (c : L) = c • (1:L) := (mul_one (c : L)).symm
    rw [inc_tmul,project_tmul,hc,map_smul,h,smul_eq_mul,mul_one]

theorem inc_injective (D : IntermediateField K L) : Function.Injective (inc D A) := by
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one D (one_ne_zero : (1:L) ≠ 0)
  exact Function.LeftInverse.injective (project_inc (A := A) ℓ hℓ)

theorem separate (D : IntermediateField K L) {z : L ⊗[K] A}
    (h : ∀ ℓ : L →ₗ[D] D, project ℓ z = 0) : z = 0 := by
  apply (TensorProduct.comm K L A).injective
  rw [map_zero]
  apply CharTwo.slice_ext
  intro μ
  rw [map_zero]
  by_contra he
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one D he
  have hh : (ℓ.restrictScalars K).lTensor A ((TensorProduct.comm K L A) z) =
      (TensorProduct.comm K D A) (project ℓ z) := by
    clear h hℓ he
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | tmul c a => rfl
  change ℓ.restrictScalars K _ = 1 at hℓ
  rw [CharTwo.slice_natural,hh,h,map_zero,map_zero] at hℓ
  exact zero_ne_one hℓ

end Descent

end
end PhaseTwo.ManuscriptSpringer
