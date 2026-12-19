import CharTwo.FamilyChange
import CharTwo.FamilyContraction

/-!
# Arbitrary base change of homology via a linear contraction

The comparison from the tensor product of homology is the canonical
algebra homomorphism. The homotopy is used only to establish that this
homomorphism is bijective. In particular the comparison is independent
of all choices in the contraction.
-/
namespace CharTwo.Family
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {B : Type*} {P : Type*} [CommRing B] [CommRing P] [Algebra B P]

namespace Periodic
variable {u : B} (D : Periodic B P u)
open scoped TensorProduct
open Algebra.TensorProduct
variable (C : Type*) [CommRing C] [Algebra B C]

namespace Contraction
variable {D} (c : Contraction D)


theorem base_cycle (a : C ⊗[B] D.H) : (D.change C).d (c.incl.baseChange C a) = 0 := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | tmul x y => rw [LinearMap.baseChange_tmul,D.change_tmul,c.incl_cycle,TensorProduct.tmul_zero]

theorem base_left (a : C ⊗[B] D.H) :
    c.read.baseChange C (c.incl.baseChange C a) = a := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul x y => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,c.read_incl]

theorem base_boundary (x : C ⊗[B] P) :
    c.read.baseChange C ((D.change C).d x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | tmul a b => rw [D.change_tmul,LinearMap.baseChange_tmul,c.read_boundary,TensorProduct.tmul_zero]

theorem base_identity (x : C ⊗[B] P) :
    c.incl.baseChange C (c.read.baseChange C x) +
      (D.change C).d (c.homotopy.baseChange C x) +
      c.homotopy.baseChange C ((D.change C).d x) = x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add,add_add_add_comm]
    exact congrArg₂ (· + ·) ha hb
  | tmul a b =>
    simp only [LinearMap.baseChange_tmul,D.change_tmul,← TensorProduct.tmul_add]
    exact congrArg (fun v => a ⊗ₜ[B] v) (c.contract b)

def basePick : C ⊗[B] D.H →ₗ[C] (D.change C).cycles :=
  (c.incl.baseChange C).codRestrict (D.change C).cycles.toSubmodule (c.base_cycle C)

theorem basePick_val (x : C ⊗[B] D.H) : (c.basePick C x).val = c.incl.baseChange C x := rfl

theorem basePick_tmul (a : C) (x : D.H) :
    c.basePick C (a ⊗ₜ[B] x) = a • D.includeCycle C (c.pick x) := by
  apply Subtype.ext
  rw [basePick_val,LinearMap.baseChange_tmul]
  change a ⊗ₜ[B] (c.pick x).val = a • (1 ⊗ₜ[B] (c.pick x).val)
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem canonical_eq (x : C ⊗[B] D.H) : D.canonical C x = (D.change C).cls (c.basePick C x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,ha,hb,map_add,map_add]
  | tmul a b =>
    rw [c.basePick_tmul C,map_smul]
    exact (congrArg (fun y => D.canonical C (a ⊗ₜ[B] y)) (c.lift b).symm).trans
      (D.canonical_tmul C a (c.pick b))

include c in
theorem canonical_bijective : Function.Bijective (D.canonical C) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rw [c.canonical_eq C,(D.change C).zero_iff] at hx
    obtain ⟨a,ha⟩ := hx
    exact (c.base_left C x).symm.trans ((congrArg (c.read.baseChange C) ha.symm).trans
      (c.base_boundary C a))
  · intro y
    obtain ⟨z,rfl⟩ := (D.change C).onto y
    refine ⟨c.read.baseChange C z.val,?_⟩
    rw [c.canonical_eq C,eq_comm,(D.change C).eq_iff]
    refine ⟨c.homotopy.baseChange C z.val,?_⟩
    have hh := c.base_identity C z.val
    rw [(D.change C).d_cycle,map_zero,add_zero] at hh
    exact eq_sub_of_add_eq' hh

end Contraction

theorem base_bijective [IsDomain B] [IsPrincipalIdealRing B] [Module.Free B P] [Module.Free B D.H] :
    Function.Bijective (D.canonical C) := by
  obtain ⟨c⟩ := D.contraction
  exact c.canonical_bijective C

end Periodic
end
end CharTwo.Family
