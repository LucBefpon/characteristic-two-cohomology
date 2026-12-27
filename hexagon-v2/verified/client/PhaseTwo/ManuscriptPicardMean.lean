import PhaseTwo.ManuscriptPicardAction
import PhaseTwo.ManuscriptOrbitCharacters
import PhaseTwo.ManuscriptOrbitTranslationProjection
import CharTwo.ScalarHopf

/-!
# Averaging over a finite group of multiplicative type

Over a splitting field, take the coefficient of the trivial character.
Applying a ground-field linear retraction to its values gives the required
functional without dividing by the order of the group.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B R T D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing D] [Algebra K D]
    {N : AffineGroup K B}

open GaloisProjection

def Diagonal (N : AffineGroup K B) : Prop :=
  ∃ s : Finset B, (∀ b ∈ s, N.GroupLike b) ∧ Submodule.span K (s : Set B) = ⊤

structure Mean (N : AffineGroup K B) where
  μ : B →ₗ[K] K
  one : μ 1 = 1
  invariant : ∀ b, CharTwo.slice μ (N.Δ b) = μ b • (1:B)

theorem Diagonal.mean (h : Diagonal N) : Nonempty (Mean N) := by
  obtain ⟨s,hs,hspan⟩ := h
  obtain ⟨μ,hμ,hkill⟩ := ManuscriptOrbit.Translation.killing N s hs
  refine ⟨⟨μ,hμ,fun b => ?_⟩⟩
  have hb : b ∈ Submodule.span K (s : Set B) := by rw [hspan]; trivial
  induction hb using Submodule.span_induction with
  | zero => rw [map_zero,map_zero,map_zero,zero_smul]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,add_smul]
  | smul t x _ hx => rw [map_smul,map_smul,hx,map_smul,smul_assoc]
  | mem b hb =>
    rw [(hs b hb).mul,slice_tmul]
    by_cases he : b = 1
    · rw [he]
    rw [hkill b hb he,zero_smul,zero_smul]

namespace Mean

def ground (μ : L ⊗[K] B →ₗ[L] L) : B →ₗ[K] K :=
  (coefficient K L).comp ((μ.restrictScalars K).comp (up L).toLinearMap)

theorem ground_apply (μ : L ⊗[K] B →ₗ[L] L) (b : B) :
    ground μ b = coefficient K L (μ ((1 : L) ⊗ₜ[K] b)) := rfl

theorem ground_slice (μ : L ⊗[K] B →ₗ[L] L) (t : B ⊗[K] B) :
    CharTwo.slice (ground μ) t =
      CharTwo.slice (coefficient K L) (CharTwo.slice μ (Scalar.tensor K L B B t)) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    rw [slice_tmul,Scalar.tensor_tmul,slice_tmul,Scalar.smul_one,slice_tmul,ground_apply]

def descend (m : Mean (N.extendField L)) : Mean N where
  μ := ground m.μ
  one := by
    change coefficient K L (m.μ 1) = 1
    rw [m.one,coefficient_one]
  invariant b := by
    rw [ground_slice,← N.extendComul_one]
    change CharTwo.slice (coefficient K L)
      (CharTwo.slice m.μ ((N.extendField L).Δ ((1 : L) ⊗ₜ[K] b))) = _
    rw [m.invariant]
    change CharTwo.slice (coefficient K L)
      (m.μ ((1 : L) ⊗ₜ[K] b) • ((1 : L) ⊗ₜ[K] (1 : B))) = _
    rw [Scalar.smul_one,slice_tmul,ground_apply]

theorem translate (m : Mean N) (z : N.Point T) (b : B) :
    CharTwo.slice m.μ (((⟨includeLeft⟩ : N.Point (B ⊗[K] T)) *
      Point.extend includeRight z).eval b) = algebraMap K T (m.μ b) := by
  have he : productMap (includeLeft : B →ₐ[K] B ⊗[K] T) (includeRight.comp z.eval) =
      Algebra.TensorProduct.map (AlgHom.id K B) z.eval := by
    apply Algebra.TensorProduct.ext'
    intro x y
    rw [productMap_apply_tmul,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
    change (x ⊗ₜ[K] (1:T)) * ((1:B) ⊗ₜ[K] z.eval y) = _
    rw [tmul_mul_tmul,mul_one,one_mul]
  change CharTwo.slice m.μ (productMap (includeLeft : B →ₐ[K] B ⊗[K] T)
    (includeRight.comp z.eval) (N.Δ b)) = _
  rw [he,← ManuscriptOrbit.Translation.sliced_map,m.invariant,map_smul,map_one,
    Algebra.smul_def,mul_one]

end Mean
end PhaseTwo.ManuscriptPicard.Unipotent
