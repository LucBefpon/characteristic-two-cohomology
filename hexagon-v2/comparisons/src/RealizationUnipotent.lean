import RealizationPrimary
import CharTwo.LocalCentralSolvable

/-! # Solvability using unipotent matrices in characteristic zero

The point predicate in the release uses two-power torsion. Here the
linear criterion is nilpotence of each difference from the identity.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open Module Module.End CharTwo CharTwo.Symbol CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {L V H : Type} [Field L] [AddCommGroup V] [Module L V]
  [Group H] {π : Action L H V}

theorem unipotentRestrict (hu : ∀ g, IsNilpotent (π g - 1))
    {U : Submodule L V} (hs : Weights.Stable π U) (g : H) :
    IsNilpotent (hs.restrict g - 1) := by
  obtain ⟨n,hn⟩ := hu g
  have he (k : ℕ) (x : U) : (((hs.restrict g - 1)^k) x).val = ((π g - 1)^k) x.val := by
    induction k with
    | zero => rw [pow_zero,pow_zero];rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih];rfl
  refine ⟨n,LinearMap.ext fun x => Subtype.ext ?_⟩
  rw [he,hn];rfl

theorem unipotentDual (hu : ∀ g, IsNilpotent (π g - 1)) (g : H) :
    IsNilpotent (dualAction π g - 1) := by
  obtain ⟨n,hn⟩ := hu g⁻¹
  have he (k : ℕ) (x : V) (e : Dual L V) :
      ((dualAction π g - 1)^k) e x = e (((π g⁻¹-1)^k) x) := by
    induction k generalizing x with
    | zero => rw [pow_zero,pow_zero];rfl
    | succ k ih =>
      rw [pow_succ',pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,← ih]
      rw [LinearMap.sub_apply (π g⁻¹),one_apply_eq_self,map_sub]
      rfl
  refine ⟨n,LinearMap.ext fun e => LinearMap.ext fun x => ?_⟩
  rw [he,hn,LinearMap.zero_apply,map_zero];rfl

theorem matrixTrace (hu : ∀ g, IsNilpotent (π g - 1)) {f : End L V} (hf : f ∈ matrixSpan π)
    (g : H) : LinearMap.trace L V (π g*f) = LinearMap.trace L V f := by
  have ht (a : H) : LinearMap.trace L V (π a) = LinearMap.trace L V 1 := by
    rw [← sub_eq_zero,← map_sub]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (hu a)).eq_zero
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    rw [← map_mul,ht,ht a]
  | zero => rw [mul_zero]
  | add _ _ _ _ hx hy => rw [mul_add,map_add,map_add,hx,hy]
  | smul _ _ _ hx => rw [mul_smul_comm,map_smul,hx,map_smul]

variable [IsAlgClosed L] [Module.Finite L V]

theorem unipotentFixed [Nontrivial V] (hu : ∀ g, IsNilpotent (π g - 1)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, π g v = v := by
  obtain ⟨W,hs,hw,h⟩ := simple_subaction π
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  obtain ⟨x,e,hx,he,hm⟩ := h.rank_one
  have ht (g : H) : e (hs.restrict g x) = e x := by
    have hy : hs.restrict g * e.smulRight x = e.smulRight (hs.restrict g x) := by
      apply LinearMap.ext
      intro y
      rw [mul_apply_eq_comp,LinearMap.smulRight_apply,map_smul,LinearMap.smulRight_apply]
    have hv := matrixTrace (unipotentRestrict hu hs) hm g
    rwa [hy,LinearMap.trace_smulRight,LinearMap.trace_smulRight] at hv
  refine ⟨x.val,fun h0 => hx (Subtype.ext h0),fun g =>
    congrArg (fun z : W => z.val) (show hs.restrict g x = x from ?_)⟩
  by_contra hn
  have hk := h.span (sub_ne_zero.mpr hn) e.ker (fun b => by
    rw [LinearMap.mem_ker,map_sub,map_sub,← mul_apply_eq_comp,← map_mul,ht,ht,sub_self])
  exact he (LinearMap.ker_eq_top.mp hk)

theorem unipotentFlag (hu : ∀ g, IsNilpotent (π g - 1)) :
    ∃ W, Chain π W (finrank L V) := by
  let S := {W : Submodule L V // Weights.Stable π W}
  have step (W : S) : ∃ U : S, U.val ≤ W.val ∧ finrank L U.val + 1 = finrank L W.val ∨
      U.val = W.val ∧ W.val = ⊥ := by
    by_cases hz : W.val = ⊥
    · exact ⟨W,.inr ⟨rfl,hz⟩⟩
    let : Nontrivial W.val := Submodule.nontrivial_iff_ne_bot.mpr hz
    obtain ⟨v,hv⟩ := exists_ne (0 : W.val)
    obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero L hv
    let : Nontrivial (Dual L W.val) := ⟨e,0,fun h => he (by rw [h];rfl)⟩
    obtain ⟨f,hf,hh⟩ := unipotentFixed (unipotentDual (unipotentRestrict hu W.property))
    have hs : Weights.Stable W.property.restrict f.ker := by
      intro g y hy
      have he' := hh g⁻¹
      change (W.property.restrict g⁻¹⁻¹).dualMap f = f at he'
      rw [inv_inv] at he'
      exact LinearMap.mem_ker.mpr ((LinearMap.congr_fun he' y).trans (LinearMap.mem_ker.mp hy))
    refine ⟨⟨_,W.property.map_subtype hs⟩,.inl ⟨W.val.map_subtype_le _,?_⟩⟩
    have hr : f.range = ⊤ := LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hf)
    have hd := LinearMap.finrank_range_add_finrank_ker f
    rw [hr,finrank_top,Module.finrank_self,add_comm] at hd
    rw [Submodule.finrank_map_subtype_eq,hd]
  choose nextW hnext using step
  let s : ℕ → S := Nat.rec ⟨⊤,fun _ _ _ => Submodule.mem_top⟩ (fun _ => nextW)
  let W (i : ℕ) := (s i).val
  refine ⟨W,fun i => (s i).property,antitone_nat_of_succ_le fun i =>
    (hnext (s i)).elim And.left (fun h => h.1.le),rfl,?_⟩
  intro i hi
  induction i with
  | zero =>
    change finrank L (⊤ : Submodule L V) + 0 = _
    rw [finrank_top,add_zero]
  | succ i ih =>
    specialize ih (by omega)
    have h : finrank L (W (i+1)) + 1 = finrank L (W i) := by
      rcases hnext (s i) with h|h
      · exact h.2
      have hz : finrank L (W i) = 0 := Submodule.finrank_eq_zero.mpr h.2
      omega
    omega

#print axioms unipotentFlag
end PhaseTwo.Manuscript.Forms.Realization
