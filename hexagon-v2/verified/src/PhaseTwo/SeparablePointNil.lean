import PhaseTwo.CoverRigid
import CharTwo.ScalarTensor

/-! # The diagonal of a purely inseparable scalar extension, on finite subalgebras -/
namespace PhaseTwo.SeparablePoint
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
open Algebra.TensorProduct

def Pure (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ x : L, ∃ (n : ℕ) (u : K), algebraMap K L u = x ^ (2 ^ n)

theorem tensor_ground (L A : Type) [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    (k : K) :
    (1 : L) ⊗ₜ[K] algebraMap K A k = algebraMap L (L ⊗[K] A) (algebraMap K L k) := by
  rw [← IsScalarTower.algebraMap_apply K L (L ⊗[K] A)]
  exact (includeRight (R := K) (A := L) (B := A)).commutes k

variable [CharP L 2] {B : Subalgebra K L} (h : Pure K L)
include h

theorem tensor_nil (w : L ⊗[K] B) :
    w - algebraMap L (L ⊗[K] B) (Scalar.extend L B.val w) ∈ nilradical (L ⊗[K] B) := by
  let z := Scalar.extend L B.val
  let := z.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap L (L ⊗[K] B)) 2 (by decide)
  induction w using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ ha hb
  | tmul l b =>
    obtain ⟨n,k,hk⟩ := h (B.val b)
    have hb : b ^ (2 ^ n) = algebraMap K B k := by
      apply Subtype.ext
      change B.val (b ^ (2 ^ n)) = B.val (algebraMap K B k)
      rw [map_pow,B.val.commutes,hk]
    apply mem_nilradical.mpr
    refine ⟨2 ^ n,?_⟩
    rw [sub_pow_char_pow,sub_eq_zero,tmul_pow,hb,← Scalar.smul_one L,tensor_ground,
      Scalar.extend_tmul,Algebra.algebraMap_self_apply,← map_pow,mul_pow,← hk,map_mul,Algebra.smul_def]

theorem tensor_ker [Algebra.FiniteType K B] :
    IsNilpotent (RingHom.ker (Scalar.extend L B.val)) := by
  let := Algebra.FiniteType.isNoetherianRing L (L ⊗[K] B)
  apply CoverField.nil_ideal (IsNoetherian.noetherian _)
  intro w hw
  simpa only [RingHom.mem_ker.mp hw,map_zero,sub_zero] using tensor_nil h w

end
end PhaseTwo.SeparablePoint
