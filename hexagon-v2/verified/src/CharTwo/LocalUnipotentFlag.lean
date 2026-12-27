import CharTwo.LocalBurnside
import CharTwo.SymbolSolvableFlag

/-!
# Common fixed vectors for unipotent matrix groups

All unipotent matrices have trace equal to the trace of the identity.
On a simple subrepresentation a rank-one matrix in the span turns
this trace identity into a nonzero fixed vector.
-/
namespace CharTwo.Symbol
open Module.End
noncomputable section
set_option autoImplicit false

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]
    {π : Action K H V} {k : ℕ} (hu : ∀ g : H, π g ^ (2^k : ℕ) = 1)

theorem matrix_trace_constant [CharP K 2] (hu : ∀ g : H, π g ^ (2^k : ℕ) = 1) (g : H) :
    LinearMap.trace K V (π g) = LinearMap.trace K V 1 := by
  have hn : IsNilpotent (π g - 1) := by
    exact ⟨2^k,by simpa only [one_pow,one_smul,hu,sub_self] using shift_power (π g) 1 k⟩
  exact sub_eq_zero.mp ((map_sub (LinearMap.trace K V) _ _).symm.trans
    (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero)

include hu

theorem matrix_trace_mul [CharP K 2] {f : Module.End K V} (hf : f ∈ matrixSpan π) (g : H) :
    LinearMap.trace K V (π g * f) = LinearMap.trace K V f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,rfl⟩ := hx
    rw [← map_mul,matrix_trace_constant hu,matrix_trace_constant hu b]
  | zero => rw [mul_zero]
  | add _ _ _ _ hx hy => rw [mul_add,map_add,map_add,hx,hy]
  | smul c _ _ hx => rw [mul_smul_comm,map_smul,hx,map_smul]

variable [IsAlgClosed K] [CharP K 2] [Module.Finite K V] [Nontrivial V]

theorem SimpleAction.fixed_vector (hs : SimpleAction π) :
    ∃ x : V, x ≠ 0 ∧ ∀ g, π g x = x := by
  obtain ⟨x,e,hx,he,hm⟩ := hs.rank_one
  have hh (g : H) : e (π g x) = e x := by
    have hy : π g * e.smulRight x = e.smulRight (π g x) := by
      apply LinearMap.ext
      intro y
      rw [mul_apply_eq_comp,LinearMap.smulRight_apply,map_smul,LinearMap.smulRight_apply]
    have hv := matrix_trace_mul hu hm g
    rwa [hy,LinearMap.trace_smulRight,LinearMap.trace_smulRight] at hv
  refine ⟨x,hx,fun g => ?_⟩
  by_contra hn
  have hk := hs.span (sub_ne_zero.mpr hn) e.ker (fun b => by
    rw [LinearMap.mem_ker,map_sub,map_sub,← mul_apply_eq_comp,← map_mul,hh,hh,sub_self])
  exact he (LinearMap.ext fun z => LinearMap.mem_ker.mp (show z ∈ e.ker by rw [hk];trivial))

theorem unipotent_fixed : ∃ x : V, x ≠ 0 ∧ ∀ g, π g x = x := by
  obtain ⟨W,hs,hw,h⟩ := simple_subaction π
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  have hp (g : H) : hs.restrict g ^ (2^k : ℕ) = 1 := by
    rw [← map_pow]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change π (g^(2^k : ℕ)) x.val = x.val
    rw [map_pow,hu,one_apply_eq_self]
  obtain ⟨x,hx,he⟩ := h.fixed_vector hp
  exact ⟨x.val,fun h => hx (Subtype.ext h),fun g => congrArg Subtype.val (he g)⟩

omit hu [IsAlgClosed K] [CharP K 2] [Module.Finite K V] [Nontrivial V] in
def dualAction (π : Action K H V) : Action K H (Module.Dual K V) where
  toFun b := (π b⁻¹).dualMap
  map_one' := by rw [inv_one,map_one];rfl
  map_mul' b c := by rw [mul_inv_rev,map_mul];rfl

theorem unipotent_hyperplane :
    ∃ W : Submodule K V, Weights.Stable π W ∧ Module.finrank K W + 1 = Module.finrank K V := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K hv
  let : Nontrivial (Module.Dual K V) := ⟨e,0,fun hh => he (by rw [hh];rfl)⟩
  have hp (g : H) : dualAction π g ^ (2^k : ℕ) = 1 := by
    rw [← map_pow]
    change (π (g^(2^k : ℕ))⁻¹).dualMap = 1
    rw [← inv_pow,map_pow,hu]
    rfl
  obtain ⟨f,hf,hh⟩ := unipotent_fixed hp
  refine ⟨f.ker,fun g y hy => ?_,?_⟩
  · have he' := hh g⁻¹
    change (π g⁻¹⁻¹).dualMap f = f at he'
    rw [inv_inv] at he'
    exact LinearMap.mem_ker.mpr ((LinearMap.congr_fun he' y).trans (LinearMap.mem_ker.mp hy))
  · have hr : f.range = ⊤ := LinearMap.range_eq_top.mpr
      (LinearMap.surjective_iff_ne_zero.mpr hf)
    have hd := LinearMap.finrank_range_add_finrank_ker f
    rw [hr,finrank_top,Module.finrank_self,add_comm] at hd
    exact hd

end
end CharTwo.Symbol
