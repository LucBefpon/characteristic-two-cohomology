import CharTwo.FamilyFixed

/-!
# The localization map on relative homology

Read the Tate class of each fixed coefficient. This procedure makes
sense for any tangent involution before proving that the map is injective.
-/
namespace CharTwo.Symbol.Tangent
noncomputable section
open Family
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} (h : Tangent s m)

open Frontier.Tate
variable [CharP A 2]

def fixedCoeff (z : (h.periodic K).cycles) (i : ℤ) : fixedRing s :=
  ⟨z.val.val.coeff i,(h.cycle_iff K z.val).mp z.prop i⟩

def readCycles : (h.periodic K).cycles →ₐ[Polynomial K] Rees K (F s m) :=
  (classes K s m).comp (h.fixedCycles K).symm.toAlgHom

theorem readCycles_coeff (z : (h.periodic K).cycles) (i : ℤ) :
    (h.readCycles K z).val.coeff i = cls s (h.fixedCoeff K z i) := by
  obtain ⟨x,rfl⟩ := (h.fixedCycles K).surjective z
  rw [readCycles,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply,classes_coeff]
  exact congrArg (cls s) (Subtype.ext (h.toCycles_coeff K x i).symm)

theorem readCycles_onto : Function.Surjective (h.readCycles K) :=
  (classes_onto K s m).comp (h.fixedCycles K).symm.surjective

theorem readCycles_boundary (x : Rees K (adic m)) :
    h.readCycles K ⟨(h.periodic K).d x,(h.periodic K).sq x⟩ = 0 := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext i
  rw [readCycles_coeff]
  apply (cls_eq_zero_iff _).mpr
  exact ⟨x.val.coeff (i+1),(h.operator_coeff K x i).symm⟩

def readH : (h.periodic K).H →ₐ[Polynomial K] Rees K (F s m) :=
  (h.periodic K).descend (h.readCycles K) (h.readCycles_boundary K)

theorem readH_coeff (z : (h.periodic K).cycles) (i : ℤ) :
    (h.readH K ((h.periodic K).cls z)).val.coeff i = cls s (h.fixedCoeff K z i) :=
  h.readCycles_coeff K z i

theorem readH_onto : Function.Surjective (h.readH K) := by
  intro y
  obtain ⟨z,hz⟩ := h.readCycles_onto K y
  exact ⟨(h.periodic K).cls z,hz⟩

end
end CharTwo.Symbol.Tangent

namespace CharTwo.Symbol
open Frontier.Tate
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 800000

namespace Comparison
variable {K A : Type} [Field K] [CommRing A] [CharP A 2] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} {h : Tangent s m} (e : Comparison K h)
include e

open Family

theorem primitive {i : ℤ} {x : A} (hx : x ∈ m ^ (-i).toNat) (he : ∃ a, transfer s a = x) :
    ∃ a ∈ m ^ (-(i+1)).toNat, transfer s a = x := by
  obtain ⟨a,rfl⟩ := he
  by_cases hi : 0 ≤ i
  · refine ⟨a,?_,rfl⟩
    rw [show (-(i+1)).toNat = 0 by omega]
    exact mem_zero (adic m) _
  · apply e.strict_aux
    rw [show (-(i+1)).toNat + 1 = (-i).toNat by omega]
    exact hx

theorem relative_injective : Function.Injective (h.readH K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨z,rfl⟩ := (h.periodic K).onto y
  apply (h.periodic K).zero_iff.mpr
  change z.val ∈ LinearMap.range (h.operator K)
  rw [← (filtration K (adic m)).toIndexedAlgebra.total z.val]
  apply Submodule.sum_mem
  intro i _
  have hc : cls s (h.fixedCoeff K z i) = 0 := by rw [← h.readH_coeff K z i,hy]; rfl
  obtain ⟨a,ha,he⟩ := e.primitive (i := i) (x := z.val.val.coeff i) (z.val.prop i)
    ((cls_eq_zero_iff _).mp hc)
  have hm : transfer s a ∈ m ^ (-(i+1-1)).toNat := by
    rw [he,add_sub_cancel_right]
    exact z.val.prop i
  refine ⟨mon K (adic m) (i+1) a ha,(h.operator_mon K ha hm).trans ?_⟩
  exact mon_congr K (adic m) (i := i+1-1) (j := i) (hx := hm)
    (hy := z.val.prop i) (by omega) he

def relative : (h.periodic K).H ≃ₐ[Polynomial K] Rees K (F s m) :=
  AlgEquiv.ofBijective (h.readH K) ⟨e.relative_injective,h.readH_onto K⟩

theorem relative_coeff (z : (h.periodic K).cycles) (i : ℤ) :
    (e.relative ((h.periodic K).cls z)).val.coeff i = cls s (h.fixedCoeff K z i) :=
  h.readH_coeff K z i

end Comparison
end
end CharTwo.Symbol
