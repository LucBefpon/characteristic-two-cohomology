import PhaseTwo.EtaleNeighborhoodIdeal
import CharTwo.Intersection

/-! # Testing flatness in degree one of an extended Rees algebra -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open Polynomial
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]


def encode (I : Ideal R) : I →ₗ[R] reesAlgebra I :=
  ((monomial 1).comp I.subtype).codRestrict (reesAlgebra I).toSubmodule (fun a =>
    reesAlgebra.monomial_mem.mpr (show a.val ∈ I^1 by rw [pow_one]; exact a.property))

def decode (I : Ideal R) : reesAlgebra I →ₗ[R] I :=
  ((lcoeff R 1).comp (reesAlgebra I).val.toLinearMap).codRestrict I (fun p => by
    have h := (mem_reesAlgebra_iff I _).mp p.property 1
    rw [pow_one] at h
    exact h)

theorem decode_encode (I : Ideal R) : (decode I).comp (encode I) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (monomial 1 x.val).coeff 1 = x.val
  rw [coeff_monomial,Finsupp.single_eq_same]

theorem encode_injective (S : Type) [CommRing S] [Algebra R S] (I : Ideal R) :
    Function.Injective ((encode I).lTensor S) := by
  have hi : Function.LeftInverse ((decode I).lTensor S) ((encode I).lTensor S) := by
    intro z
    rw [← LinearMap.comp_apply,← LinearMap.lTensor_comp,decode_encode,LinearMap.lTensor_id]
    rfl
  exact hi.injective

def contract (S : Type) [CommRing S] [Algebra R S] (I : Ideal R) : S ⊗[R] I →ₗ[R] S :=
  (TensorProduct.rid R S).toLinearMap.comp (I.subtype.lTensor S)

theorem contract_tmul {I : Ideal R} (s : S) (x : I) :
    contract S I (s ⊗ₜ[R] x) = s * algebraMap R S x.val := by
  rw [contract,LinearMap.comp_apply,LinearMap.lTensor_tmul,LinearEquiv.coe_coe,
    TensorProduct.rid_tmul,Algebra.smul_def,mul_comm]
  rfl

theorem encode_tmul {I : Ideal R} (s : S) (x : I) :
    (encode I).lTensor S (s ⊗ₜ[R] x) =
      algebraMap S (S ⊗[R] reesAlgebra I) s * (1 ⊗ₜ[R] encode I x) := by
  rw [LinearMap.lTensor_tmul,Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rfl

theorem encode_smul (S : Type) [CommRing S] [Algebra R S] {I : Ideal R} (r : R) (x : I) :
    1 ⊗ₜ[R] encode I (r • x) =
      algebraMap S (S ⊗[R] reesAlgebra I) (algebraMap R S r) *
      (1 ⊗ₜ[R] encode I x) := by
  rw [← encode_tmul,LinearMap.lTensor_tmul,map_smul,← TensorProduct.smul_tmul,
    Algebra.smul_def,mul_one]


end
end PhaseTwo.EtaleNeighborhood
