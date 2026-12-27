import PhaseTwo.EtaleNeighborhoodRees
import PhaseTwo.EtaleNeighborhoodSupport

/-! # Simultaneous approximation in an ideal and its extended Rees algebra -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]


theorem encode_mul {I P : Ideal R} {J : Ideal (S ⊗[R] reesAlgebra I)}
    (h : ∀ r ∈ P, algebraMap S _ (algebraMap R S r) ∈ J)
    (x : I) (hx : x.val ∈ P * I) : 1 ⊗ₜ[R] encode I x ∈ J := by
  have he : ∃ h' : x.val ∈ I, 1 ⊗ₜ[R] encode I ⟨x.val,h'⟩ ∈ J := by
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro r hr a ha
      refine ⟨I.mul_mem_left r ha,?_⟩
      change 1 ⊗ₜ[R] encode I (r • (⟨a,ha⟩ : I)) ∈ J
      rw [encode_smul]
      exact J.mul_mem_right _ (h r hr)
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨I.add_mem ha hb,?_⟩
    change 1 ⊗ₜ[R] encode I ((⟨a,ha⟩ : I) + ⟨b,hb⟩) ∈ J
    rw [map_add,TensorProduct.tmul_add]
    exact J.add_mem ha' hb'
  exact he.choose_spec

theorem approximate_tensor {I : Ideal R} {m : Ideal S}
    {J : Ideal (S ⊗[R] reesAlgebra I)}
    (hm : ∀ s : S, ∃ r, algebraMap R S r - s ∈ m)
    (hj : ∀ s ∈ m, algebraMap S (S ⊗[R] reesAlgebra I) s ∈ J)
    (z : S ⊗[R] I) :
    ∃ x : I, algebraMap R S x.val - contract S I z ∈ m ∧
      1 ⊗ₜ[R] encode I x - (encode I).lTensor S z ∈ J := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    obtain ⟨r,hr⟩ := hm s
    refine ⟨r • a,?_,?_⟩
    · change algebraMap R S (r * a.val) - contract S I _ ∈ m
      rw [contract_tmul,map_mul,← sub_mul]
      exact m.mul_mem_right _ hr
    rw [encode_tmul,encode_smul,← sub_mul,← map_sub]
    exact J.mul_mem_right _ (hj _ hr)
  | add u v hu hv =>
    obtain ⟨x,hx,hx'⟩ := hu
    obtain ⟨y,hy,hy'⟩ := hv
    refine ⟨x + y,?_,?_⟩
    · rw [Submodule.coe_add,map_add,map_add,add_sub_add_comm]
      exact m.add_mem hx hy
    rw [map_add,TensorProduct.tmul_add,map_add,add_sub_add_comm]
    exact J.add_mem hx' hy'


end
end PhaseTwo.EtaleNeighborhood
