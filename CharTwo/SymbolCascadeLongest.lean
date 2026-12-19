import CharTwo.SymbolCascadeCell

/-!
# Identification of the longest character action

A normalizer preserving the positive unipotent subgroup preserves
each normalized highest line of a nonzero induced module. Thus it
fixes the corresponding character. The sum of the positive roots
is strictly dominant, so fixing all dominant characters fixes the
entire lattice, including the central directions.
-/
namespace CharTwo.AffineGroup.Flag
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : Module.End ℤ F.P}

theorem Implements.weight {M : Type} [AddCommGroup M] [Module K M]
    {π : Action K (G.Point K) M} {z : G.Point K} (hz : F.Implements z w)
    {i : F.P} {v : M} (hv : v ∈ d.weights.eig π i) : π z v ∈ d.weights.eig π (w i) := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,he⟩ := hz t
  have hm : F.T.τ t * z = z * F.T.τ u := by rw [← hu,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  have hw := (d.weights.mem_eig _).mp hv (F.T.τ u) ⟨u,rfl⟩
  change _ = F.T.χ i _ • _ at hw
  change _ = F.T.χ (w i) _ • _
  rw [← mul_apply_eq_comp,← map_mul,hm,map_mul,mul_apply_eq_comp,hw,map_smul,
    F.T.χ_apply,F.T.χ_apply,he]

theorem Implements.fixes {z : G.Point K} (hz : F.Implements z w)
    (hu : ∀ u ∈ F.U, z⁻¹*u*z ∈ F.U) (B : BigCell d.weights)
    (h : d.ContractsBoth) {i : F.P} (hn : G.Induced d.weights i ≠ ⊥) : w i = i := by
  obtain ⟨s⟩ := Data.normal_section B h hn
  let π := inducedAct d.weights i
  have hf : ∀ u ∈ d.weights.upper, π u (π z s.f) = π z s.f := by
    intro u hu'
    have he : u*z = z*(z⁻¹*u*z) := by simp [mul_assoc]
    rw [← mul_apply_eq_comp,← map_mul,he,map_mul,mul_apply_eq_comp]
    exact congrArg (π z) (s.fixed _ (hu u hu'))
  have he := s.line B.oppositeCell (π z s.f) hf
  have hi := (s.highest B.oppositeCell B.normalizes).1
  have h₁ : π z s.f ∈ d.weights.eig π i := he.symm ▸ (d.weights.eig π i).smul_mem _ hi
  have h₂ : π z s.f ∈ d.weights.eig π (w i) := hz.weight hi
  have hv : π z s.f ≠ 0 := by
    intro hv
    have hh := congrArg (π z⁻¹) hv
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at hh
    exact s.nonzero hh
  by_contra hj
  obtain ⟨t,ht,hn'⟩ := d.weights.separate hj
  exact hn' (smul_left_injective K hv (((d.weights.mem_eig π).mp h₂ t ht).symm.trans
    ((d.weights.mem_eig π).mp h₁ t ht)))

namespace Data
theorem Signed.fix_all (h : d.Signed) (hw : ∀ i, d.Dominant i → w i = i) (x : F.P) : w x = x := by
  let y := ∑ b ∈ d.roots, b
  let n : ℤ := ∑ b ∈ d.roots, |Lattice.pair x (d.coroot b)|
  have hy (a : F.P) (ha : a ∈ d.roots) : 1 ≤ Lattice.pair y (d.coroot a) := by
    rw [show y = _ from rfl,sum_pair]
    have := h.strictly_dominant ha
    omega
  have h₁ : d.Dominant y := fun a ha => (by have := hy a ha; omega)
  have h₂ : d.Dominant (x+n • y) := by
    intro a ha
    rw [add_pair,smul_pair]
    have h₃ : |Lattice.pair x (d.coroot a)| ≤ n :=
      Finset.single_le_sum (fun i _ => abs_nonneg (Lattice.pair x (d.coroot i))) ha
    have h₄ := mul_le_mul_of_nonneg_left (hy a ha) ((abs_nonneg _).trans h₃)
    rw [mul_one] at h₄
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans (h₃.trans h₄))
  have he := hw _ h₂
  rw [map_add,map_smul,hw y h₁,add_left_inj] at he
  exact he

namespace RootGroups.RootSpaces
variable [CharP K 2] {p : d.RootGroups} (h : p.RootSpaces) (hd : F.DenseProduct)
    (sections : ∀ i, d.Dominant i → G.Induced d.weights i ≠ ⊥)
include h hd sections

theorem expansion : d.Expansion := by
  obtain ⟨z,hu,hz⟩ := d.longest
  have hs : F.Implements (z*p.n) (d.w₀.toLinearMap * d.cascadeAction) :=
    Implements.mul hz p.implements
  have hm : ∀ u ∈ F.U, (z*p.n)⁻¹*u*(z*p.n) ∈ F.U := by
    intro u h'
    have he := h.lower (unipotents_conj h' ((hu u).mp h'.1))
    rw [mul_inv_rev]
    simpa only [mul_assoc] using he
  have hx := h.support.signed.fix_all (w := d.w₀.toLinearMap * d.cascadeAction) (fun i hi =>
    hs.fixes hm (h.cell hd) (p.contracts h.support.positive) (sections i hi))
  apply d.expansion_iff.mpr
  apply LinearMap.ext
  intro x
  have he := hx (d.cascadeAction x)
  rw [mul_apply_eq_comp,d.cascade_involution] at he
  exact he.symm

theorem implements : F.Implements p.n d.w₀.toLinearMap := by
  rw [← d.expansion_iff.mp (h.expansion hd sections)]
  exact p.implements

end RootGroups.RootSpaces
end Data
end
end CharTwo.AffineGroup.Flag
