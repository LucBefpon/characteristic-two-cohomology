import PhaseTwo.ManuscriptPicardAction

/-!
# From a cocycle of translations to a ground-field character

Tensor coefficients detect equality even for nonreduced kernels. If all
coefficients are scalar, evaluation at the origin already recovers the
whole cocycle. The action law makes that unit a character.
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

namespace Action

variable {ι κ τ : Type} [Fintype τ] {M : Action N A}
    {u : ι → A} {v : κ → A} {x : τ → ι} {y : τ → κ}

structure Cocycle (M : Action N A) (u : ι → A) (v : κ → A) where
  w : (B ⊗[K] A)ˣ
  left : ∀ i, M.co (u i) = w.val * (1 ⊗ₜ[K] u i)
  right : ∀ j, M.co (v j) = w.inv * (1 ⊗ₜ[K] v j)

theorem cocycle {f : R →ₐ[K] A} (ho : M.Over f)
    (ht : ∑ i, u (x i) * v (y i) = 1) (he : ∀ i j, ∃ r, f r = u i * v j) :
    Nonempty (M.Cocycle u v) := by
  let r := (includeRight : A →ₐ[K] B ⊗[K] A)
  have hp (i j) : M.co (u i) * M.co (v j) = r (u i) * r (v j) := by
    obtain ⟨c,hc⟩ := he i j
    rw [← map_mul,← map_mul,← hc]
    exact ho _ _ _ c
  have ht' : ∑ i, r (u (x i)) * r (v (y i)) = 1 := by
    rw [show (∑ i, r (u (x i)) * r (v (y i))) = r (∑ i, u (x i) * v (y i)) by
      simp only [map_sum,map_mul],ht,map_one]
  obtain ⟨w,hw,hw'⟩ := unit_ratio (x := x) (y := y)
    (u := fun i => r (u i)) (v := fun j => r (v j))
    (U := fun i => M.co (u i)) (V := fun j => M.co (v j)) hp ht'
  exact ⟨⟨w,hw,hw'⟩⟩

def atOrigin (B : Type) [CommRing B] [Algebra K B] (e : A →ₐ[K] K) : B ⊗[K] A →ₐ[K] B :=
  productMap (AlgHom.id K B) ((Algebra.ofId K B).comp e)

theorem atOrigin_slice (e : A →ₐ[K] K) (μ : B →ₗ[K] K) (t : B ⊗[K] A) :
    μ (atOrigin B e t) = e (CharTwo.slice μ t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul b a =>
    rw [atOrigin,productMap_apply_tmul,AlgHom.id_apply,AlgHom.comp_apply,Algebra.ofId_apply,
      mul_comm,← Algebra.smul_def,map_smul,slice_tmul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem scalar_left (e : A →ₐ[K] K) (t : B ⊗[K] A)
    (hs : ∀ μ : B →ₗ[K] K, ∃ c : K, CharTwo.slice μ t = algebraMap K A c) :
    t = atOrigin B e t ⊗ₜ[K] (1:A) := by
  apply CharTwo.slice_ext
  intro μ
  obtain ⟨c,hc⟩ := hs μ
  rw [slice_tmul,atOrigin_slice,hc,e.commutes,Algebra.algebraMap_self_apply,
    Algebra.smul_def,mul_one]

theorem group_of_frame {b : B} (ht : ∑ i, u (x i)*v (y i) = 1)
    (e : A →ₐ[K] K) (he : ∀ i, M.co (u i) = b ⊗ₜ[K] u i) : N.GroupLike b := by
  have h (T : Type) [CommRing T] [Algebra K T] (z : N.Point T) (g : A →ₐ[K] T) (i : ι) :
      M.act z g (u i) = z.eval b * g (u i) := by
    rw [← M.co_eval,he,productMap_apply_tmul]
  have ht' (T : Type) [CommRing T] [Algebra K T] (g : A →ₐ[K] T) :
      ∑ i, g (u (x i)) * g (v (y i)) = 1 := by
    simp only [← map_mul,← map_sum,ht,map_one]
  apply group_like
  · refine cancel_frame (u := fun i => e (u i)) (v := fun j => e (v j))
      (x := x) (y := y) (ht' K e) (fun i => ?_)
    have hi := h K 1 e i
    rw [M.one,Point.one_eval,Algebra.algebraMap_self_apply] at hi
    exact hi.symm.trans (one_mul _).symm
  intro T _ _ z z'
  let g := (Algebra.ofId K T).comp e
  refine cancel_frame (u := fun i => g (u i)) (v := fun j => g (v j))
    (x := x) (y := y) (ht' T g) (fun i => ?_)
  rw [← h,M.mul,h,h,mul_assoc]

theorem Cocycle.character (d : M.Cocycle u v) (e : A →ₐ[K] K)
    (ht : ∑ i, u (x i) * v (y i) = 1)
    (hs : ∀ μ : B →ₗ[K] K, ∃ c : K, CharTwo.slice μ d.w.val = algebraMap K A c) :
    ∃ χ : Characters N, (∀ i, M.Weight χ (u i)) ∧ ∀ j, M.Weight χ⁻¹ (v j) := by
  let b := Units.map (atOrigin B e).toMonoidHom d.w
  have hw : d.w.val = b.val ⊗ₜ[K] (1:A) := scalar_left e d.w.val hs
  have he (i) : M.co (u i) = b.val ⊗ₜ[K] u i := by
    rw [d.left,hw,tmul_mul_tmul,mul_one,one_mul]
  have hw' : d.w.inv = b.inv ⊗ₜ[K] (1:A) := by
    apply d.w.isUnit.mul_right_inj.mp
    rw [d.w.val_inv,hw,tmul_mul_tmul,b.val_inv,mul_one]
    rfl
  refine ⟨⟨b,group_of_frame (M := M) ht e he⟩,fun i => (M.weight_iff _ _).mpr (he i),?_⟩
  intro j
  apply (M.weight_iff _ _).mpr
  rw [d.right,hw',tmul_mul_tmul,mul_one,one_mul]
  rfl

end Action
end PhaseTwo.ManuscriptPicard.Unipotent
