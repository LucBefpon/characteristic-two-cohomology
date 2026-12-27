import PhaseTwo.ManuscriptPicardMean
import PhaseTwo.ManuscriptPicardUMotion

/-!
# Projection onto a ground-field character space

The projection works over every test algebra. No decomposition of the
whole representation into ground-field characters is assumed.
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

open ManuscriptOrbit.Translation

namespace Mean

def shifted (z : N.Point T) : N.Point (B ⊗[K] T) :=
  (⟨includeLeft⟩ : N.Point (B ⊗[K] T)) * Point.extend includeRight z

def compare (z : N.Point T) (g : A →ₐ[K] T) : B ⊗[K] A →ₐ[K] B ⊗[K] T :=
  productMap (shifted z).eval (includeRight.comp g)

theorem compare_slice (m : Mean N) (z : N.Point T) (g : A →ₐ[K] T) (t : B ⊗[K] A) :
    CharTwo.slice m.μ (compare z g t) = g (CharTwo.slice m.μ t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul b a =>
    rw [compare,productMap_apply_tmul]
    change CharTwo.slice m.μ ((shifted z).eval b * ((1 : B) ⊗ₜ[K] g a)) = _
    rw [sliced_mul,shifted,m.translate,slice_tmul,map_smul,Algebra.smul_def]

theorem compare_co (M : Action N A) (z : N.Point T) (g : A →ₐ[K] T) (a : A) :
    compare z g (M.co a) =
      Algebra.TensorProduct.map (AlgHom.id K B) (M.act z g) (M.co a) := by
  rw [compare,M.co_eval,shifted,M.mul,← M.natural]
  exact M.expanded_co _ _

theorem compare_left (z : N.Point T) (g : A →ₐ[K] T) (χ : Characters N) :
    compare z g (χ.val.val ⊗ₜ[K] (1:A)) = χ.val.val ⊗ₜ[K] z.eval χ.val.val := by
  rw [compare,productMap_apply_tmul,map_one,mul_one,shifted,(character_group χ).eval_mul]
  change (χ.val.val ⊗ₜ[K] (1:T)) * ((1:B) ⊗ₜ[K] z.eval χ.val.val) = _
  rw [tmul_mul_tmul,mul_one,one_mul]

end Mean

namespace Action

variable (M : Action N A) (m : Mean N)

def project (χ : Characters N) (a : A) : A :=
  CharTwo.slice m.μ (χ.val.inv ⊗ₜ[K] (1:A) * M.co a)

theorem project_weight (χ : Characters N) (a : A) :
    M.Weight χ (M.project m χ a) := by
  intro T _ _ z g
  have h := m.compare_slice z g (χ⁻¹.val.val ⊗ₜ[K] (1:A) * M.co a)
  rw [map_mul,Mean.compare_left z g χ⁻¹,Mean.compare_co] at h
  let t := Algebra.TensorProduct.map (AlgHom.id K B) (M.act z g) (M.co a)
  change CharTwo.slice m.μ ((χ.val.inv ⊗ₜ[K] z.eval χ.val.inv) * t) =
    g (CharTwo.slice m.μ (χ.val.inv ⊗ₜ[K] (1:A) * M.co a)) at h
  have he : (χ.val.inv ⊗ₜ[K] z.eval χ.val.inv) * t =
      ((χ.val.inv ⊗ₜ[K] (1:T)) * t) * ((1:B) ⊗ₜ[K] z.eval χ.val.inv) := by
    rw [mul_right_comm,tmul_mul_tmul,mul_one,one_mul]
  rw [he,sliced_mul] at h
  dsimp only [project]
  rw [← h,sliced_map,map_mul,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,map_one]
  change CharTwo.slice m.μ ((χ.val.inv ⊗ₜ[K] (1:T)) * t) =
    z.eval χ.val.val * (_ * z.eval χ.val.inv)
  rw [mul_left_comm,← map_mul,χ.val.val_inv,map_one,mul_one]

theorem project_fixed {χ : Characters N} {a : A} (h : M.Weight χ a) :
    M.project m χ a = a := by
  rw [project,(M.weight_iff _ _).mp h,tmul_mul_tmul,χ.val.inv_val,one_mul,
    slice_tmul,m.one,one_smul]

theorem project_mul {χ : Characters N} {a : A} (h : M.Weight χ a) (b : A) :
    M.project m 1 (a*b) = a * M.project m χ⁻¹ b := by
  have he : (χ.val.val ⊗ₜ[K] a)*M.co b =
      ((χ.val.val ⊗ₜ[K] (1:A))*M.co b) * ((1:B) ⊗ₜ[K] a) := by
    rw [mul_right_comm,tmul_mul_tmul,mul_one,one_mul]
  change CharTwo.slice m.μ (1 * M.co (a*b)) = _
  rw [one_mul,map_mul,(M.weight_iff _ _).mp h,he,sliced_mul,mul_comm]
  rfl

theorem project_one : M.project m 1 1 = 1 := by
  apply M.project_fixed
  intro T _ _ z g
  change _ = z.eval 1 * _
  rw [map_one,map_one,map_one,one_mul]

end Action
end PhaseTwo.ManuscriptPicard.Unipotent
