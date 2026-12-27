import PhaseTwo.ManuscriptSteinbergSelfPrimary

/-! # Triangularization of a group of p-power exponent -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

open Module.End

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]
    {π : Symbol.Action K H V} {k p : ℕ} [Fact p.Prime] [CharP K p] (hu : ∀ g : H, π g ^ (p^k : ℕ) = 1)

theorem matrix_trace_constant (hu : ∀ g : H, π g ^ (p^k : ℕ) = 1) (g : H) :
    LinearMap.trace K V (π g) = LinearMap.trace K V 1 := by
  have hn : IsNilpotent (π g - 1) := by
    exact ⟨p^k,by rw [difference_power (K := K) (π g) k,hu,sub_self]⟩
  exact sub_eq_zero.mp ((map_sub (LinearMap.trace K V) _ _).symm.trans
    (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero)

include hu

theorem matrix_trace_mul {f : Module.End K V} (hf : f ∈ matrixSpan π) (g : H) :
    LinearMap.trace K V (π g * f) = LinearMap.trace K V f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,rfl⟩ := hx
    rw [← map_mul,matrix_trace_constant hu,matrix_trace_constant hu b]
  | zero => rw [mul_zero]
  | add _ _ _ _ hx hy => rw [mul_add,map_add,map_add,hx,hy]
  | smul c _ _ hx => rw [mul_smul_comm,map_smul,hx,map_smul]

variable [IsAlgClosed K] [Module.Finite K V] [Nontrivial V]

theorem fixed_vector (hs : SimpleAction π) :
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
  have hp (g : H) : hs.restrict g ^ (p^k : ℕ) = 1 := by
    rw [← map_pow]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change π (g^(p^k : ℕ)) x.val = x.val
    rw [map_pow,hu,one_apply_eq_self]
  obtain ⟨x,hx,he⟩ := fixed_vector hp h
  exact ⟨x.val,fun h => hx (Subtype.ext h),fun g => congrArg Subtype.val (he g)⟩

theorem unipotent_hyperplane :
    ∃ W : Submodule K V, Weights.Stable π W ∧ Module.finrank K W + 1 = Module.finrank K V := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K hv
  let : Nontrivial (Module.Dual K V) := ⟨e,0,fun hh => he (by rw [hh];rfl)⟩
  have hp (g : H) : dualAction π g ^ (p^k : ℕ) = 1 := by
    rw [← map_pow]
    change (π (g^(p^k : ℕ))⁻¹).dualMap = 1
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

section
omit [Nontrivial V] hu

theorem unipotent_chain (hu : ∀ g : H, π g ^ (p^k : ℕ) = 1) :
    ∃ W, Chain π W (Module.finrank K V) := by
  let S := {W : Submodule K V // Weights.Stable π W}
  have step (W : S) :
      ∃ U : S, U.val ≤ W.val ∧ Module.finrank K U.val = Module.finrank K W.val - 1 := by
    by_cases hz : W.val = ⊥
    · exact ⟨W,le_rfl,by rw [Submodule.finrank_eq_zero.mpr hz]⟩
    let : Nontrivial W.val := Submodule.nontrivial_iff_ne_bot.mpr hz
    have hp (g : H) : W.property.restrict g ^ (p^k : ℕ) = 1 := by
      rw [← map_pow]
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change π (g^(p^k : ℕ)) x.val = x.val
      rw [map_pow,hu,one_apply_eq_self]
    obtain ⟨U,hs,hd⟩ := unipotent_hyperplane hp
    exact ⟨⟨_,W.property.map_subtype hs⟩,W.val.map_subtype_le U,by
      rw [Submodule.finrank_map_subtype_eq,← hd,Nat.add_sub_cancel]⟩
  choose f hf hr using step
  let s : ℕ → S := Nat.rec ⟨⊤,fun _ _ _ => Submodule.mem_top⟩ (fun _ => f)
  let W (i : ℕ) := (s i).val
  refine ⟨W,fun i => (s i).property,antitone_nat_of_succ_le fun i => hf (s i),rfl,?_⟩
  intro i hi
  induction i with
  | zero =>
    change Module.finrank K (⊤ : Submodule K V) + 0 = _
    rw [finrank_top,add_zero]
  | succ i ih =>
    have hh : Module.finrank K (W (i+1)) = Module.finrank K (W i) - 1 := hr (s i)
    rw [hh]
    specialize ih (by omega)
    omega


end

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
