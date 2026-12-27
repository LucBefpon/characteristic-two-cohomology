import CharTwo.SymbolFlagForm

/-!
# Closed invariant locus of flag tensors

The compatibility of the slot kernels has cubic equations in the
tensor entries. At a tuple with nonzero value these equations express
all earlier derivatives by the derivatives in the given block.
-/
namespace CharTwo.Projective.FlagForm
open Symbol Function
noncomputable section
set_option autoImplicit false

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H] {n : ℕ}
    {y : FlagForm K V n}

theorem Coherent.expand (h : Coherent y) (k : Fin n) (x z : Slots n → V)
    (i : Slots n) (hi : i.fst.val < k.val+1) (v : V) :
    y x * (y x * y (update z i v) -
      ∑ j : Fin (k.val+1), y (update x ⟨k,j⟩ v) * y (update z i (x ⟨k,j⟩))) = 0 := by
  by_cases hx : y x = 0
  · rw [hx,zero_mul]
  let t := y x • v - combine x k (block y x k v)
  have ht : t ∈ flag y (k.val+1) := by
    apply h.compatible k x hx
    rw [LinearMap.mem_ker,show t = _ from rfl,map_sub,map_smul,h.alt.combine,sub_self]
  have hh : y.toLinearMap z i t = 0 := ht i hi z
  dsimp only [t, combine] at hh
  rw [map_sub,map_smul,map_sum] at hh
  simp only [MultilinearMap.toLinearMap_apply,map_smul,smul_eq_mul,block_apply] at hh
  rw [hh,mul_zero]

def cubic (K : Type) [Field K] [Module K V] (k : Fin n) (x z : Slots n → V)
    (i : Slots n) (v : V) : pol K (FlagForm K V n) :=
  coord (Form.atTuple x) * (coord (Form.atTuple x) * coord (Form.atTuple (update z i v)) -
    ∑ j : Fin (k.val+1), coord (Form.atTuple (update x ⟨k,j⟩ v)) *
      coord (Form.atTuple (update z i (x ⟨k,j⟩))))

theorem cubic_apply (y : FlagForm K V n) (k : Fin n) (x z : Slots n → V) (i : Slots n) (v : V) :
    (cubic K k x z i v).val y =
    y x * (y x * y (update z i v) -
      ∑ j : Fin (k.val+1), y (update x ⟨k,j⟩ v) * y (update z i (x ⟨k,j⟩))) := by
  change ev y (cubic K k x z i v) = _
  simp only [cubic,map_mul,map_sub,map_sum]
  rfl

theorem closed (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :
    Closed K {y : FlagForm K V n | Coherent y} := by
  intro y hy
  constructor
  · intro x k i j hn he
    exact hy (coord (Form.atTuple x)) (mem_vanish.mpr fun _ h => h.alt x k i j hn he)
  intro k x hx v hv i hi z
  have hc := hy (cubic K k x z i v) (mem_vanish.mpr fun y h =>
    (cubic_apply _ _ _ _ _ _).trans (h.expand k x z i hi v))
  have he (j : Fin (k.val+1)) : y (update x ⟨k,j⟩ v) = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) j
  rw [cubic_apply] at hc
  simp only [he,zero_mul,Finset.sum_const_zero,sub_zero] at hc
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hx)).resolve_left hx

theorem stable (π : Action K H V) (n : ℕ) :
    Stable (Form.act (Slots n) π) {y : FlagForm K V n | Coherent y} := by
  intro g c y hy
  let a := π g⁻¹
  have he (x : Slots n → V) : (c • Form.act (Slots n) π g y) x = c * y (a ∘ x) := rfl
  constructor
  · intro x k i j hn hx
    rw [he,hy.alt _ k i j hn (by simp only [comp_apply,hx]),mul_zero]
  intro k x hx v hv i hi z
  rw [he] at hx
  have ht : a v ∈ LinearMap.ker (block y (a ∘ x) k) := by
    apply LinearMap.mem_ker.mpr
    funext j
    have hh : (c • Form.act (Slots n) π g y) (update x ⟨k,j⟩ v) = 0 :=
      congrFun (LinearMap.mem_ker.mp hv) j
    rw [he,comp_update] at hh
    exact (mul_eq_zero.mp hh).resolve_left (left_ne_zero_of_mul hx)
  rw [he,comp_update,hy.compatible k _ (right_ne_zero_of_mul hx) ht i hi (a ∘ z),mul_zero]

theorem flag_stable {π : Action K H V} {g : H} {c : K} (hc : c ≠ 0)
    (he : Form.act (Slots n) π g y = c • y) (m : ℕ) {v : V} (hv : v ∈ flag y m) :
    π g v ∈ flag y m := by
  intro i hi x
  have h := DFunLike.congr_fun he (update x i (π g v))
  rw [Form.act_apply,comp_update,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
    one_apply_eq_self,hv i hi,smul_apply,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

end
end CharTwo.Projective.FlagForm
