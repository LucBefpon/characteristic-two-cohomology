import CharTwo.FamilyPeriodic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Base change of a one-periodic algebra complex

The composite below is the canonical map on homology after scalar
extension. It exists over every commutative algebra, independently
of any choice of representatives or splitting.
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


theorem parameter_base :
    algebraMap C (C ⊗[B] P) (algebraMap B C u) = 1 ⊗ₜ[B] algebraMap B P u :=
  (IsScalarTower.algebraMap_apply B C (C ⊗[B] P) u).symm.trans
    (Algebra.TensorProduct.algebraMap_apply' _)

theorem product_base (x y : C ⊗[B] P) :
    D.d.baseChange C (x*y) =
      x * D.d.baseChange C y + y * D.d.baseChange C x +
      algebraMap C (C ⊗[B] P) (algebraMap B C u) * D.d.baseChange C x * D.d.baseChange C y := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [add_mul,map_add,hx,hy]
    simp only [map_add]
    simp only [add_mul,mul_add]
    ring
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [mul_add,map_add,hy,hz]
      simp only [map_add]
      simp only [add_mul,mul_add]
      ring
    | tmul r b =>
      rw [parameter_base]
      simp only [tmul_mul_tmul,LinearMap.baseChange_tmul,D.product,
        TensorProduct.tmul_add,one_mul,mul_comm r c]

def change : Periodic C (C ⊗[B] P) (algebraMap B C u) where
  d := D.d.baseChange C
  sq x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | tmul c a => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,D.sq,TensorProduct.tmul_zero]
  one := by rw [one_def,LinearMap.baseChange_tmul,D.one,TensorProduct.tmul_zero]
  product := D.product_base C

theorem change_tmul (c : C) (a : P) :
    (D.change C).d (c ⊗ₜ[B] a) = c ⊗ₜ[B] D.d a :=
  LinearMap.baseChange_tmul D.d _ _

def includeCycle : D.cycles →ₐ[B] (D.change C).cycles :=
  ((Algebra.TensorProduct.includeRight : P →ₐ[B] C ⊗[B] P).comp D.cycles.val).codRestrict
    ((D.change C).cycles.restrictScalars B) (fun z => by
    change (D.change C).d (1 ⊗ₜ[B] z.val) = 0
    rw [D.change_tmul,D.d_cycle,TensorProduct.tmul_zero])

theorem includeCycle_val (z : D.cycles) :
    (D.includeCycle C z).val = 1 ⊗ₜ[B] z.val := rfl

def includeH : D.H →ₐ[B] (D.change C).H :=
  D.descend (R := (D.change C).H) (((D.change C).cls.restrictScalars B).comp (D.includeCycle C)) fun a =>
    (D.change C).zero_iff.mpr ⟨1 ⊗ₜ[B] a,D.change_tmul C 1 a⟩

def canonical : C ⊗[B] D.H →ₐ[C] (D.change C).H :=
  Algebra.TensorProduct.lift (Algebra.ofId C _) (D.includeH C) (fun c x => Algebra.commutes c (D.includeH C x))

theorem canonical_tmul (c : C) (z : D.cycles) :
    D.canonical C (c ⊗ₜ[B] D.cls z) = c • (D.change C).cls (D.includeCycle C z) := by
  exact (lift_tmul (Algebra.ofId C _) (D.includeH C)
    (fun r x => Algebra.commutes r (D.includeH C x)) c (D.cls z)).trans
      (Algebra.smul_def c ((D.change C).cls (D.includeCycle C z))).symm

end Periodic
end
end CharTwo.Family
