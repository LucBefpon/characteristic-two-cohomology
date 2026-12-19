import CharTwo.SymbolWeights
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Abel

/-!
# Solvability of a faithful action preserving a complete flag

On each successive quotient the action is scalar. Commutators of
two operators lowering filtration by r and s modulo the identity
lower it by r+s.
-/
namespace CharTwo.Symbol
open scoped commutatorElement
noncomputable section
set_option autoImplicit false

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]
    {π : Action K H V} {W : ℕ → Submodule K V} {n : ℕ}

structure Chain (π : Action K H V) (W : ℕ → Submodule K V) (n : ℕ) : Prop where
  stable : ∀ i, Weights.Stable π (W i)
  descending : Antitone W
  start : W 0 = ⊤
  rank : ∀ i ≤ n, Module.finrank K (W i) + i = n

namespace Chain
variable (h : Chain π W n)

def lower (h : Chain π W n) (r : ℕ) : Subgroup H where
  carrier := {g | ∀ i, ∀ v ∈ W i, π g v - v ∈ W (i+r)}
  one_mem' := by
    intro i v _
    rw [map_one,one_apply_eq_self,sub_self]; exact Submodule.zero_mem _
  mul_mem' := by
    intro g k hg hk i v hv
    have ha := (W (i+r)).add_mem (hg i _ (h.stable i k v hv)) (hk i v hv)
    rwa [sub_add_sub_cancel,← mul_apply_eq_comp,← map_mul] at ha
  inv_mem' := by
    intro g hg i v hv
    have ha := (W (i+r)).neg_mem (hg i _ (h.stable i g⁻¹ v hv))
    rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,neg_sub] at ha

theorem comm_mem {g k : H} {r : ℕ}
    (hm : ∀ i, ∀ v ∈ W i, π g (π k v) - π k (π g v) ∈ W (i+r)) : ⁅g,k⁆ ∈ h.lower r := by
  intro i v hv
  have he := hm i _ (h.stable i g⁻¹ _ (h.stable i k⁻¹ v hv))
  rw [commutatorElement_def]
  simp only [map_mul,mul_apply_eq_comp]
  rwa [← mul_apply_eq_comp (π g) (π g⁻¹),← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,
    ← mul_apply_eq_comp (π k) (π k⁻¹),← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at he

theorem comm_lower {g k : H} {r s : ℕ} (hg : g ∈ h.lower r) (hk : k ∈ h.lower s) :
    ⁅g,k⁆ ∈ h.lower (r+s) := by
  apply h.comm_mem
  intro i v hv
  have a := hg (i+s) _ (hk i v hv)
  have b := hk (i+r) _ (hg i v hv)
  rw [Nat.add_assoc,Nat.add_comm s r] at a
  rw [Nat.add_assoc] at b
  have c := (W _).sub_mem a b
  rw [map_sub,map_sub] at c
  convert c using 1
  abel

variable [Module.Finite K V]
include h

theorem finish : W n = ⊥ :=
  Submodule.finrank_eq_zero.mp (by have := h.rank n le_rfl; omega)

theorem diagonal (g : H) (i : ℕ) (v : V) (hv : v ∈ W i) :
    ∃ c : K, π g v - c • v ∈ W (i+1) := by
  by_cases h' : v ∈ W (i+1)
  · exact ⟨0,by rw [zero_smul,sub_zero];exact h.stable _ g v h'⟩
  have hi : i < n := by
    by_contra! hn
    have he := h.descending hn hv
    rw [h.finish,Submodule.mem_bot] at he
    exact h' (he ▸ (W _).zero_mem)
  let S := W (i+1) ⊔ Submodule.span K {v}
  have hle : S ≤ W i := sup_le (h.descending (Nat.le_succ _))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  have hlt : W (i+1) < S := lt_of_le_of_ne le_sup_left fun he => h'
    ((show S ≤ W (i+1) from he.ge) ((show Submodule.span K {v} ≤ S from le_sup_right) (Submodule.subset_span (Set.mem_singleton v))))
  have heq : S = W i := by
    apply Submodule.eq_of_le_of_finrank_le hle
    have h1 := h.rank i hi.le
    have h2 := h.rank (i+1) hi
    have h3 := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp (show π g v ∈ S by rw [heq];exact h.stable i g v hv)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨c,by rw [← hxy,add_sub_cancel_right];exact hx⟩

theorem comm_one (g k : H) : ⁅g,k⁆ ∈ h.lower 1 := by
  apply h.comm_mem
  intro i v hv
  have step (a b : H) {c d : K} (ha : π a v - c • v ∈ W (i+1))
      (hb : π b v - d • v ∈ W (i+1)) : π a (π b v) - (d*c) • v ∈ W (i+1) := by
    have he := (W _).add_mem (h.stable _ a _ hb) ((W _).smul_mem d ha)
    rwa [map_sub,map_smul,smul_sub,sub_add_sub_cancel,← mul_smul] at he
  obtain ⟨c,hc⟩ := h.diagonal g i v hv
  obtain ⟨d,hd⟩ := h.diagonal k i v hv
  have hh := (W _).sub_mem (step g k hc hd) (step k g hd hc)
  rwa [mul_comm c d,sub_sub_sub_cancel_right] at hh

theorem derived (m : ℕ) : Subgroup.derivedSeries H m ≤ h.lower m := by
  have one : Subgroup.derivedSeries H 1 ≤ h.lower 1 :=
    Subgroup.commutator_le.mpr fun g _ k _ => h.comm_one g k
  induction m with
  | zero =>
    intro g _ i v hv
    exact (W i).sub_mem (h.stable _ g v hv) hv
  | succ m ih =>
    cases m with
    | zero => exact one
    | succ m =>
      apply Subgroup.commutator_le.mpr
      exact fun g hg k hk => h.comm_lower (ih hg)
        (one (Subgroup.derivedSeries_antitone H (Nat.succ_le_succ (Nat.zero_le m)) hk))

theorem solvable (hf : Function.Injective π) : Group.IsSolvable H := by
  refine ⟨n,bot_unique fun g hg => ?_⟩
  rw [Subgroup.mem_bot]
  apply hf
  apply LinearMap.ext
  intro v
  have hh := h.derived n hg 0 v (by rw [h.start];exact Submodule.mem_top)
  rw [zero_add,h.finish,Submodule.mem_bot,sub_eq_zero] at hh
  rw [hh,map_one,one_apply_eq_self]

end Chain
end
end CharTwo.Symbol
