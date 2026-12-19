import CharTwo.VertexTopDerivative

/-!
# Squares from the regular weight

Any left translate of the highest section of weight 2ρ, multiplied
by the original section, has a square root in the same induced
space. This avoids requiring ρ itself to be an integral character.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open CharTwo.Lattice Symbol CharTwo.AffineGroup.Cartier
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {v : G.lie} {x : A}

theorem inducedSpace_root (hx : x^2 ∈ d.inducedSpace (a+a)) : x ∈ d.inducedSpace a := by
  rw [d.mem_inducedSpace,map_pow] at hx
  apply AffineGroup.induced_square _ _ hx
  rintro _ ⟨t,rfl⟩
  change F.T.χ (a+a) _ = F.T.χ a _ ^ 2
  rw [F.T.χ_apply,F.T.χ_apply,character_add,Units.val_mul,pow_two]

variable [Algebra.FiniteType K A] {r : d.RootGroups}

theorem RootGroups.RootSpaces.lie_cases (h : r.RootSpaces) (hc : F.T.SelfCentralizing)
    {M : Type} [AddCommGroup M] [Module K M]
    (L : G.lie →ₗ[K] M) (W : Submodule K M)
    (ht : ∀ v ∈ subgroupLie F.T.τ.range, L v ∈ W)
    (hp : ∀ a, ∀ ha : a ∈ d.roots, L (r.root a ha).plus.vector ∈ W)
    (hm : ∀ a, ∀ ha : a ∈ d.roots, L (r.root a ha).minus.vector ∈ W) (v : G.lie) : L v ∈ W := by
  obtain ⟨S,w,hw,he⟩ := F.T.ad_expansion v
  rw [← he,map_sum]
  apply W.sum_mem
  intro a ha
  obtain ⟨hv,hn⟩ := hw a ha
  by_cases hz : a = 0
  · subst a
    exact ht _ (hc _ hv)
  rcases h.support a hz _ hn hv with ha' | ha'
  · obtain ⟨c,hc'⟩ := h.plus _ ha' _ hv
    rw [hc',map_smul]
    exact W.smul_mem _ (hp _ ha')
  obtain ⟨c,hc'⟩ := h.minus _ ha' _ (by rw [neg_neg];exact hv)
  rw [hc',map_smul]
  exact W.smul_mem _ (hm _ ha')

theorem RootGroups.RootSpaces.kills (h : r.RootSpaces) (hc : F.T.SelfCentralizing)
    (ht : ∀ v ∈ subgroupLie F.T.τ.range, field G v x = 0)
    (hp : ∀ a, ∀ ha : a ∈ d.roots, field G (r.root a ha).plus.vector x = 0)
    (hm : ∀ a, ∀ ha : a ∈ d.roots, field G (r.root a ha).minus.vector x = 0) (v : G.lie) :
    field G v x = 0 := h.lie_cases hc ((field G).flip x) ⊥ ht hp hm v

namespace SectionData
variable (p : d.SectionData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing)

include hr hc

theorem highestRho_product (g : G.Point K) (v : G.lie) :
    field G v (p.highestRho h * G.regularL g (p.highestRho h)) = 0 := by
  obtain ⟨he,hl⟩ := (induced_iff p.separates).mp (p.highestRho_mem h)
  apply h.kills hc _ _ _ v
  · intro t ht
    rw [field_product,he.tangent p.separates ht,(he.left g).tangent p.separates ht,
      mul_smul_comm,mul_smul_comm,mul_comm (G.regularL _ _),← add_smul,CharTwo.add_self_eq_zero,zero_smul]
  · intro a ha
    rw [field_product,commute p.separates,
      p.highestRho_derivative h hr ha (p.parameters.root a ha).plus.vector_weight,
      map_zero,mul_zero,mul_zero,add_zero]
  intro a ha
  rw [field_product,commute p.separates,hl.kills p.separates,map_zero,mul_zero,mul_zero,add_zero]

theorem highestRho_square (s : G.Smooth) (g : G.Point K) :
    ∃ x ∈ d.inducedSpace d.rootSum, x ^ 2 = p.highestRho h * G.regularL g (p.highestRho h) ∧
      p.parameters.upperChart (G.regularL g (p.highestRho h)) = p.parameters.upperChart x ^ 2 := by
  have hh := smooth_square p.separates s (p.highestRho_product h hr hc g)
  obtain ⟨x,hx⟩ := squares_root (fun a => IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)) hh
  refine ⟨x,inducedSpace_root ?_,hx,?_⟩
  · rw [hx]
    exact inducedSpace_mul (p.highestRho_mem h) (d.inducedSpace_stable _ _ _ (p.highestRho_mem h))
  rw [← map_pow,hx,map_mul,highestRho,p.topSection_chart,one_mul]

end SectionData
end CharTwo.AffineGroup.Flag.Data
