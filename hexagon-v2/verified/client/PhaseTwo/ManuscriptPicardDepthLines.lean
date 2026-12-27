import PhaseTwo.ManuscriptPicardDepthDirections

/-!
# A transverse line on which one relation is monic

Replacing a chosen linear form by an indeterminate keeps the
normalizing forms and the other coordinates constant. Specializing
the indeterminate back gives a retraction.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

open CharTwo Module

variable {K ι σ : Type} [Field K] [Fintype ι] [Fintype σ] {n : ℕ}

abbrev Poly (ι K : Type) [Field K] := MvPolynomial ι K

def form : (ι → K) →ₗ[K] Poly ι K where
  toFun u := ∑ i, u i • MvPolynomial.X i
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.smul_sum,mul_smul]

theorem form_single (i : ι) : form (Pi.single i (1:K)) = MvPolynomial.X i := by
  change ∑ j, ((Pi.single i (1:K) : ι → K) j) • MvPolynomial.X j = _
  simp [Pi.single_apply,ite_smul]

def move (v : ι → K) (y : Poly ι K) : Poly ι K →ₐ[K] (Poly ι K)[X] :=
  MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + v i • (X - C y))

theorem move_form (u v : ι → K) (y : Poly ι K) :
    move v y (form u) = C (form u) + (u ⬝ᵥ v) • (X - C y) := by
  change move v y (∑ i, u i • MvPolynomial.X i) =
    CAlgHom (R := K) (∑ i, u i • MvPolynomial.X i) + _
  simp only [move,map_sum,map_smul,MvPolynomial.aeval_X,smul_add,smul_smul,
    Finset.sum_add_distrib,dotProduct,Finset.sum_smul]
  rfl

omit [Fintype ι] in
theorem move_back (v : ι → K) (y a : Poly ι K) : eval y (move v y a) = a := by
  let q := (aeval y : (Poly ι K)[X] →ₐ[Poly ι K] Poly ι K).restrictScalars K
  have he : q.comp (move v y) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,move,MvPolynomial.aeval_X,map_add,map_smul,map_sub]
    change aeval y (C (MvPolynomial.X i)) + v i • (aeval y X - aeval y (C y)) = _
    rw [aeval_C,aeval_C,aeval_X,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,
      sub_self,smul_zero,add_zero]
    rfl
  have h : aeval y (move v y a) = a := DFunLike.congr_fun he a
  exact h

def forms (w : σ → ι → K) : Poly σ K →ₐ[K] Poly ι K := MvPolynomial.aeval (form ∘ w)

omit [Fintype σ] in
theorem move_forms {w : σ → ι → K} {v : ι → K} (hw : ∀ i, w i ⬝ᵥ v = 0)
    (y : Poly ι K) :
    (move v y).toRingHom.comp (forms w).toRingHom = C.comp (forms w).toRingHom := by
  have h : (move v y).comp (forms w) = (CAlgHom (R := K)).comp (forms w) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,forms,MvPolynomial.aeval_X,Function.comp_apply,
      move_form,hw,zero_smul,add_zero]
    rfl
  exact congrArg AlgHom.toRingHom h

omit [Fintype σ] in
theorem move_monic {w : σ → ι → K} {u v : ι → K} (hw : ∀ i, w i ⬝ᵥ v = 0)
    (hu : u ⬝ᵥ v = 1) {f : (Poly σ K)[X]} (hf : f.Monic) :
    (move v (form u) (f.eval₂ (forms w).toRingHom (form u))).Monic := by
  have he : move v (form u) (form u) = X := by
    rw [move_form,hu,one_smul,add_comm,sub_add_cancel]
  change ((move v (form u)).toRingHom _).Monic
  rw [hom_eval₂,move_forms hw,show (move v (form u)).toRingHom (form u) = _ from he,
    ← eval₂_map,eval₂_C_X]
  exact hf.map _

omit [Fintype σ] in
theorem move_fixed {w : σ → ι → K} {u v : ι → K} (hw : ∀ i, w i ⬝ᵥ v = 0)
    (hu : u ⬝ᵥ v = 0) (y : Poly ι K) (f : (Poly σ K)[X]) :
    move v y (f.eval₂ (forms w).toRingHom (form u)) =
      C (f.eval₂ (forms w).toRingHom (form u)) := by
  have he : move v y (form u) = C (form u) := by rw [move_form,hu,zero_smul,add_zero]
  change (move v y).toRingHom _ = _
  rw [hom_eval₂,move_forms hw,show (move v y).toRingHom (form u) = _ from he,hom_eval₂]

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
