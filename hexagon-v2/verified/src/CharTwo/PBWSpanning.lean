import CharTwo.PBWCoordinates
import CharTwo.BarBlock

/-! # Square-free monomials span the height-one coordinate algebra -/
namespace CharTwo.AffineGroup.Parameters
noncomputable section
set_option autoImplicit false
variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {b : Module.Basis ι K G.lie}
    (p : G.Parameters b)

def mono (s : Finset ι) : A := ∏ i ∈ s, p.c i

@[simp] theorem mono_empty : p.mono ∅ = 1 := Finset.prod_empty

def monomials : Submodule K A := Submodule.span K (Set.range p.mono)

theorem mono_mem (s : Finset ι) : p.mono s ∈ p.monomials := Submodule.subset_span ⟨s, rfl⟩

variable (hsq : ∀ x ∈ G.m, x ^ 2 = 0)

include hsq in
theorem mul_mem (i : ι) {x : A} (hx : x ∈ p.monomials) : p.c i * x ∈ p.monomials := by
  classical
  change x ∈ Submodule.span K (Set.range p.mono) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    by_cases hi : i ∈ s
    · have h : p.mono s = p.c i * p.mono (s.erase i) := (Finset.mul_prod_erase s p.c hi).symm
      rw [h, ← mul_assoc, ← pow_two, hsq _ (p.mem i), zero_mul]
      exact p.monomials.zero_mem
    · have h : p.mono (insert i s) = p.c i * p.mono s := Finset.prod_insert hi
      rw [← h]
      exact p.mono_mem _
  | zero => rw [mul_zero]; exact p.monomials.zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact p.monomials.add_mem ha hb
  | smul c x _ h => rw [mul_smul_comm]; exact p.monomials.smul_mem c h

variable [Module.Finite K A]

include hsq in
theorem monomials_eq_top : p.monomials = ⊤ := by
  apply top_unique
  intro x hx_top
  clear hx_top
  have hx : x ∈ Algebra.adjoin K (Set.range p.c) := by rw [p.adjoin_eq_top hsq]; trivial
  have h : ∀ y ∈ p.monomials, x * y ∈ p.monomials := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun _ hy => p.mul_mem hsq i hy
    | algebraMap c =>
      intro y hy
      rw [← Algebra.smul_def]
      exact p.monomials.smul_mem c hy
    | add a b _ _ ha hb =>
      intro y hy
      rw [add_mul]
      exact p.monomials.add_mem (ha y hy) (hb y hy)
    | mul a b _ _ ha hb =>
      intro y hy
      rw [mul_assoc]
      exact ha _ (hb _ hy)
  have h₁ := p.mono_mem ∅
  rw [p.mono_empty] at h₁
  simpa only [mul_one] using h 1 h₁

include hsq in
/-- Nonempty square-free monomials detect functionals in the augmentation ideal. -/
theorem detect (u : G.Dual) (h₁ : u.lin 1 = 0)
    (h : ∀ s : Finset ι, s.Nonempty → u.lin (p.mono s) = 0) : u = 0 := by
  apply Dual.ext
  intro x
  have hx : x ∈ p.monomials := by rw [p.monomials_eq_top hsq]; trivial
  change x ∈ Submodule.span K (Set.range p.mono) at hx
  change u.lin x = 0
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [mono_empty, h₁]
    exact h _ hs
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, zero_add]
  | smul c x _ h => rw [map_smul, h, smul_zero]

variable [LinearOrder ι]

/-- The matrix of evaluation at the nonconstant monomials. -/
def evaluations :
    Bar.augmentationIdeal (Dual.augmentation G) →ₗ[K] (Bar.Block ι → K) where
  toFun u a := u.val.lin (p.mono (Bar.Block.equivFinset ι a).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hsq in
theorem evaluations_injective : Function.Injective p.evaluations := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply Subtype.ext
  refine p.detect hsq u.val u.property ?_
  intro s hs
  let a := (Bar.Block.equivFinset ι).symm ⟨s, hs⟩
  have ha : (Bar.Block.equivFinset ι a).val = s :=
    congrArg Subtype.val ((Bar.Block.equivFinset ι).apply_symm_apply ⟨s, hs⟩)
  rw [← ha]
  exact congrFun hu a

include p hsq in
theorem aug_bound [Fintype ι] :
    Module.finrank K (Bar.augmentationIdeal (Dual.augmentation G)) ≤ Fintype.card (Bar.Block ι) := by
  rw [← Module.finrank_pi K]
  exact LinearMap.finrank_le_finrank_of_injective (p.evaluations_injective hsq)

end
end CharTwo.AffineGroup.Parameters
