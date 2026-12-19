import CharTwo.VertexCentralCharacter
import CharTwo.VertexTorusMaximal
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Character lattice quotients and the corresponding embedded tori

A split quotient of the actual character lattice gives a closed torus
inside the given torus. In particular a character admitting a dual
cocharacter cuts out a torus, on points and on the Lie algebra.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice

namespace Lattice
variable {r m : ℕ} {K : Type} [Field K]

def pullPoints (K : Type) [Field K] (f : Lattice r →ₗ[ℤ] Lattice m) :
    TorusPoints K m →* TorusPoints K r where
  toFun t i := character (f (unitVector i)) t
  map_one' := funext fun _ => character_one _
  map_mul' t u := funext fun _ => character_mul _ t u

theorem char_sum {ι : Type} (s : Finset ι) (b : ι → Lattice m) (t : TorusPoints K m) :
    character (∑ i ∈ s, b i) t = ∏ i ∈ s, character (b i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,character_zero,Finset.prod_empty]
  | insert i s hi ih => rw [Finset.sum_insert hi,character_add,ih,Finset.prod_insert hi]

theorem character_pull (f : Lattice r →ₗ[ℤ] Lattice m) (t : TorusPoints K m) (b : Lattice r) :
    character b (pullPoints K f t) = character (f b) t := by
  conv_rhs => rw [← sum_unit b,map_sum,char_sum]
  simp only [map_smul,character_smul]
  rfl

def dualMap (f : Lattice r →ₗ[ℤ] Lattice m) (v : Lattice m) : Lattice r :=
  fun i => pair (f (unitVector i)) v

theorem pull_cochar (f : Lattice r →ₗ[ℤ] Lattice m) (v : Lattice m) (z : Kˣ) :
    pullPoints K f (cocharacter v z) = cocharacter (dualMap f v) z :=
  funext fun _ => character_pair _ v z

structure Cut (a : Lattice r) where
  rank : ℕ
  restrict : Lattice r →ₗ[ℤ] Lattice rank
  sectionMap : Lattice rank →ₗ[ℤ] Lattice r
  right : ∀ b, restrict (sectionMap b) = b
  kills : restrict a = 0
  lift : ∀ b, ∃ z : ℤ, sectionMap (restrict b) = b - z • a

theorem cut_exists {a v : Lattice r} (he : pair a v = 1) : Nonempty (Cut a) := by
  let l : Lattice r →ₗ[ℤ] ℤ := {
    toFun := fun b => pair b v
    map_add' := fun _ _ => add_pair _ _ _
    map_smul' := fun _ _ => smul_pair _ _ _ }
  let M := l.ker
  let π : Lattice r →ₗ[ℤ] Lattice r := LinearMap.id - l.smulRight a
  have hπ (b) : π b = b - pair b v • a := rfl
  have hk (b) : π b ∈ M := by
    apply LinearMap.mem_ker.mpr
    change pair (π b) v = 0
    rw [hπ,sub_pair,smul_pair,he,mul_one,sub_self]
  let e := (Module.finBasis ℤ M).equivFun
  refine ⟨⟨_,e.toLinearMap.comp (π.codRestrict M hk),M.subtype.comp e.symm.toLinearMap,
    fun b => ?_,?_,fun b => ⟨pair b v,?_⟩⟩⟩
  · change e (π.codRestrict M hk (e.symm b).val) = b
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    have hz : pair (e.symm b).val v = 0 := (e.symm b).property
    change π (e.symm b).val = (e.symm b).val
    rw [hπ,hz,zero_smul,sub_zero]
  · change e (π.codRestrict M hk a) = 0
    apply (map_eq_zero_iff e e.injective).mpr
    apply Subtype.ext
    change π a = 0
    rw [hπ,he,one_smul,sub_self]
  change (e.symm (e (π.codRestrict M hk b))).val = _
  rw [e.symm_apply_apply]
  exact hπ b

namespace Cut
variable {a : Lattice r} (D : Cut a)

theorem inj {y : Lattice r} (hy : pair a y = 2) {b : Lattice r} (hb : pair b y = 0)
    (he : D.restrict b = 0) : b = 0 := by
  obtain ⟨z,hz⟩ := D.lift b
  rw [he,map_zero,eq_comm,sub_eq_zero] at hz
  rw [hz,smul_pair,hy] at hb
  rw [hz,show z = 0 by omega,zero_smul]

theorem killed (t : TorusPoints K D.rank) : character a (pullPoints K D.restrict t) = 1 := by
  rw [character_pull,D.kills,character_zero]

theorem recover {t : TorusPoints K r} (h : character a t = 1) :
    pullPoints K D.restrict (pullPoints K D.sectionMap t) = t := by
  funext i
  change character (D.restrict (unitVector i)) (pullPoints K D.sectionMap t) = t i
  rw [character_pull]
  obtain ⟨z,hz⟩ := D.lift (unitVector i)
  rw [hz,sub_eq_add_neg,character_add,character_neg,character_smul,h,one_zpow,inv_one,
    mul_one,character_unit]

theorem cochar {y : Lattice r} (hy : pair a y = 0) (z : Kˣ) :
    pullPoints K D.restrict (cocharacter (dualMap D.sectionMap y) z) = cocharacter y z := by
  rw [← pull_cochar]
  exact D.recover (by rw [character_pair,hy,zpow_zero])

end Cut
end Lattice
end
end CharTwo
