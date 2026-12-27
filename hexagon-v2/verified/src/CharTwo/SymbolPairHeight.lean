import CharTwo.SymbolPair

/-!
# The sum of the two heights and the diagonal subgroup

The product action inherits the root-height inequalities in each
direction. Under restriction to the diagonal, the height of the
resulting character is exactly the sum. Thus both the inequalities
and a uniform bound on any subspace descend to the diagonal.
-/
namespace CharTwo.Symbol.Weights
noncomputable section
set_option autoImplicit false

variable {K Γ Λ V : Type} [Field K] [Group Γ] [AddCommGroup V] [Module K V]
  {W : Weights K Γ Λ} {ρ π τ : Action K Γ V}

namespace Commutes
variable (c : Commutes ρ π) (h : W.UnitLaws) (d : W.Split ρ) (b : W.Split π)

/-- A change in either weight is strict in the corresponding height.
No bound on the other component is required in the strict case. -/
theorem proj_cross {x : V} {i j : Λ × Λ} (hx : x ∈ (pair h).eig c.both i) (g u : Γ)
    (step : (i.1 ≠ j.1 ∧ d.proj j.1 (ρ g x - x) = 0) ∨
      (i.2 ≠ j.2 ∧ b.proj j.2 (π u x - x) = 0) ∨
      (d.proj j.1 (ρ g x - x) = 0 ∧ b.proj j.2 (π u x - x) = 0)) :
    (c.split h d b).proj j (c.both (g,u) x - x) = 0 := by
  obtain ⟨hl,hr⟩ := (c.eig_iff h).mp hx
  rw [map_sub,sub_eq_zero,c.proj_apply h d b,c.proj_apply h d b,both_apply]
  rcases step with ⟨hne,hg⟩ | ⟨hne,hu⟩ | ⟨hg,hu⟩
  · rw [map_sub,sub_eq_zero] at hg
    rw [c.proj_both d b,c g u,← c.rev.proj_other d,hg,c.proj_both d b,
      d.proj_other hne.symm hl,map_zero]
  · rw [map_sub,sub_eq_zero] at hu
    rw [← c.proj_other b,hu,b.proj_other hne.symm hr,map_zero]
  · rw [map_sub,sub_eq_zero] at hg hu
    rw [c.proj_both d b,c g u,← c.rev.proj_other d,hg,
      c.rev.proj_other d,← c.proj_both d b,hu]

theorem raises (up : d.Raises) (up' : b.Raises) : (c.split h d b).Raises := by
  rintro ⟨g,u⟩ ⟨hg,hu⟩ i x hx j hj
  change W.ht j.1 + W.ht j.2 ≤ W.ht i.1 + W.ht i.2 at hj
  obtain ⟨hl,hr⟩ := (c.eig_iff h).mp hx
  apply c.proj_cross h d b hx
  rcases lt_or_ge (W.ht j.1) (W.ht i.1) with h₁ | h₁
  · exact Or.inl ⟨fun he => h₁.ne (congrArg W.ht he.symm),up g hg _ _ hl _ h₁.le⟩
  rcases lt_or_ge (W.ht j.2) (W.ht i.2) with h₂ | h₂
  · exact Or.inr (Or.inl ⟨fun he => h₂.ne (congrArg W.ht he.symm),up' u hu _ _ hr _ h₂.le⟩)
  exact Or.inr (Or.inr ⟨up g hg _ _ hl _ (by omega),up' u hu _ _ hr _ (by omega)⟩)

theorem lowers (down : d.Lowers) (down' : b.Lowers) : (c.split h d b).Lowers := by
  rintro ⟨g,u⟩ ⟨hg,hu⟩ i x hx j hj
  change W.ht i.1 + W.ht i.2 ≤ W.ht j.1 + W.ht j.2 at hj
  obtain ⟨hl,hr⟩ := (c.eig_iff h).mp hx
  apply c.proj_cross h d b hx
  rcases lt_or_ge (W.ht i.1) (W.ht j.1) with h₁ | h₁
  · exact Or.inl ⟨fun he => h₁.ne (congrArg W.ht he),down g hg _ _ hl _ h₁.le⟩
  rcases lt_or_ge (W.ht i.2) (W.ht j.2) with h₂ | h₂
  · exact Or.inr (Or.inl ⟨fun he => h₂.ne (congrArg W.ht he),down' u hu _ _ hr _ h₂.le⟩)
  exact Or.inr (Or.inr ⟨down g hg _ _ hl _ (by omega),down' u hu _ _ hr _ (by omega)⟩)

theorem level_product {x : V} {m n : ℤ} (hl : x ∈ d.level m) (hr : x ∈ b.level n) :
    x ∈ (c.split h d b).level (m+n) := by
  rintro ⟨g,u⟩ i hi
  change m+n < W.ht i.1 + W.ht i.2 at hi
  rw [c.proj_apply h d b,both_apply]
  by_cases hx : m < W.ht i.1
  · rw [c.proj_both d b,c g u,← c.rev.proj_other d,hl g _ hx,map_zero,map_zero]
  · rw [← c.proj_other b,hr u _ (by omega),map_zero,map_zero]

end Commutes

/-- Compatibility of the character labels with multiplication and height. -/
structure SumLaw (W : Weights K Γ Λ) where
  join : Λ × Λ → Λ
  χ : ∀ p, ∀ t ∈ W.torus, W.χ (join p) t = W.χ p.1 t * W.χ p.2 t
  ht : ∀ p, W.ht (join p) ≤ W.ht p.1 + W.ht p.2

namespace SumLaw
variable (a : SumLaw W) {h : W.UnitLaws} {δ : Action K (Γ × Γ) V}
  (hd : ∀ g x, τ g x = δ (g,g) x)
  (p : (pair h).Split δ)

include hd in
theorem restrict_eig {x : V} {i : Λ × Λ} (hx : x ∈ (pair h).eig δ i) :
    x ∈ W.eig τ (a.join i) := by
  intro t ht
  rw [hd,a.χ i t ht]
  exact (mem_eig _ _).mp hx (t,t) ⟨ht,ht⟩

include a hd p in
theorem restrict_split : W.Split τ := by
  intro x
  rw [← p.sum_proj x]
  apply (W.splitPart τ).sum_mem
  exact fun i _ => eig_splitPart (a.restrict_eig hd (p.weight_proj i x))

include a hd in
theorem restrict_bound {x : V} {m : ℤ} (hx : p.Bound m x) :
    (a.restrict_split hd p).Bound m x := by
  intro j hj
  rw [← p.sum_proj x,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : m < (pair h).ht i
  · rw [hx i hi,map_zero]
  refine (a.restrict_split hd p).proj_other ?_ (a.restrict_eig hd (p.weight_proj i x))
  intro he
  rw [he] at hj
  exact hi (hj.trans_le (a.ht i))

include a hd in
theorem restrict_raises (exactHeight : ∀ i, W.ht (a.join i) = W.ht i.1 + W.ht i.2)
    (up : p.Raises) : (a.restrict_split hd p).Raises := by
  let d := a.restrict_split hd p
  intro g hg i x hx j hj
  rw [hd,← p.sum_proj x,map_sum, ← Finset.sum_sub_distrib,map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : p.proj k x ∈ W.eig τ (a.join k) := a.restrict_eig hd (p.weight_proj k x)
  by_cases he : a.join k = i
  · let z := δ (g,g) (p.proj k x) - p.proj k x
    change d.proj j z = 0
    rw [← p.sum_proj z,map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases he' : j = a.join l
    · have hle : (pair h).ht l ≤ (pair h).ht k := by
        rw [he',← he,exactHeight,exactHeight] at hj
        exact hj
      have hz : p.proj l z = 0 := up (g,g) ⟨hg,hg⟩ k _ (p.weight_proj _ _) _ hle
      rw [hz,map_zero]
    · exact d.proj_other he' (a.restrict_eig hd (p.weight_proj _ _))
  · have hh : ∀ t ∈ W.torus, ∀ y, p.proj k (τ t y) = τ t (p.proj k y) := by
      intro t ht y
      rw [hd,hd,p.torus_proj (show (t,t) ∈ (pair h).torus from ⟨ht,ht⟩),
        (mem_eig _ _).mp (p.weight_proj k y) (t,t) ⟨ht,ht⟩]
    have heq := d.natural d (p.proj k) hh i x
    rw [d.proj_same hx,d.proj_other (Ne.symm he) hk] at heq
    rw [heq,map_zero,sub_zero,map_zero]

end SumLaw
end
end CharTwo.Symbol.Weights
