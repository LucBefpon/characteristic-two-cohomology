import CharTwo.LocalSimpleTorus

/-!
# Image and kernel in the two odd grades

The commutator with the negative highest-root vector shifts the actual
torus weight projections. Every negative degree-one weight space is
hit by the commutator. The argument uses the rank-one identity and
one-dimensionality of the root spaces, without a choice of root constants.
-/

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b : F.P} {x y : G.lie}

omit [Infinite K] in
theorem Torus.Weight.ad {r : ℕ} {T : G.Torus r} {b c : Lattice r}
    (hx : T.Weight b x) (hy : T.Weight c y) : T.Weight (b+c) (G.model.ad x y) := by
  intro t
  rw [← localAd_ad,hx,hy,map_smul,G.model.ad_symm,map_smul,G.model.ad_symm,
    smul_smul,character_add,Units.val_mul,mul_comm]

namespace Flag.Data

theorem weightProj_weight (d : F.Data) (a : F.P) (x : G.lie) :
    F.T.Weight a (d.weightProj a x) := d.adEig.mp (d.adSplit.weight_proj _ _)

theorem weightProj_ad (d : F.Data) (hx : F.T.Weight a x) (b : F.P) (y : G.lie) :
    d.weightProj (a+b) (G.model.ad x y) = G.model.ad x (d.weightProj b y) := by
  rw [← d.adSplit.sum_proj y,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hc := d.weightProj_weight c y
  by_cases he : b = c
  · subst b
    rw [show d.adSplit.proj c y = d.weightProj c y from rfl,
      d.weightProj_same hc,d.weightProj_same (hx.ad hc)]
  rw [show d.adSplit.proj c y = d.weightProj c y from rfl,
    d.weightProj_other he hc,d.weightProj_other (fun h => he (add_left_cancel h)) (hx.ad hc),
    map_zero]

theorem weightProj_kernel (d : F.Data) (hx : F.T.Weight a x)
    (hy : G.model.ad x y = 0) (b : F.P) : G.model.ad x (d.weightProj b y) = 0 := by
  rw [← d.weightProj_ad hx,hy,map_zero]

theorem weightProj_induction (d : F.Data) (M : Submodule K G.lie)
    (h : ∀ b, d.weightProj b x ∈ M) : x ∈ M := by
  rw [← d.adSplit.sum_proj x]
  exact M.sum_mem fun i _ => h i

def firstRoots (d : F.Data) (a : F.P) := d.roots.filter (fun b => Lattice.pair b (d.coroot a) = 1)

namespace Grade
variable (g : d.Grade d.roots a)
include g

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem partition (hb : b ∈ d.roots) :
    b = a ∨ b ∈ d.firstRoots a ∨ b ∈ d.perp d.roots a := by
  by_cases h : b = a
  · exact Or.inl h
  have hl := g.nonneg hb
  have hu := g.one hb h
  by_cases he : Lattice.pair b (d.coroot a) = 0
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hb,he⟩))
  exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hb,by omega⟩))

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem reflected (hb : b ∈ d.firstRoots a) : a - b ∈ d.firstRoots a := by
  have ⟨hb,hp⟩ := Finset.mem_filter.mp hb
  have he := g.sys.signed _ g.high.1 _ hb
  rw [reflection_apply,hp,one_smul,neg_sub] at he
  refine Finset.mem_filter.mpr ⟨he.resolve_left (fun h => ?_),?_⟩
  · have hh := g.nonneg h
    rw [sub_pair,hp,g.two] at hh
    omega
  · rw [sub_pair,g.two,hp]
    decide

theorem hit (h : p.RootSpaces) (hb : b ∈ d.firstRoots a) (hx : F.T.Weight (-b) x) :
    x ∈ LinearMap.range (G.model.ad (p.vectors a)) := by
  let r := p.root _ g.root
  obtain ⟨hc,hp⟩ := Finset.mem_filter.mp (g.reflected hb)
  let v := (p.root _ hc).plus.vector
  have hv : F.T.Weight (a-b) v := (p.root _ hc).plus.vector_weight
  have he : F.T.Weight (-b) (G.model.ad (p.vectors a) v) := by
    have hw := (p.vectors_weight g.root).ad hv
    rw [sub_eq_add_neg,neg_add_cancel_left] at hw
    exact hw
  have hn : G.model.ad (p.vectors a) v ≠ 0 := by
    rw [p.vectors_eq g.root,G.model.ad_symm]
    exact g.lower_injective r hc hp hv (h.plus_nonzero hc)
  have hh := (Finset.mem_filter.mp hb).1
  obtain ⟨c,hc'⟩ := h.minus b hh _ he
  obtain ⟨u,hu⟩ := h.minus b hh _ hx
  have hn' : c ≠ 0 := fun hz => hn (by rw [hc',hz,zero_smul])
  exact ⟨u • c⁻¹ • v,by rw [map_smul,map_smul,hc',inv_smul_smul₀ hn',hu]⟩

theorem perp_zero (p : d.RootGroups) (hb : b ∈ d.perp d.roots a)
    (hx : F.T.Weight b x) : G.model.ad (p.vectors a) x = 0 := by
  exact g.mixed hb (by decide : (-1:ℤ) ≠ 0) (by decide : (1:ℤ) ≠ 0)
    (by rw [neg_one_smul,one_smul];exact (p.vectors_weight g.root).ad hx)

theorem high_zero {I : Type} (B : d.CorootBasis I) [Fintype I] (h : p.RootSpaces)
    (hx : F.T.Weight a x) (hk : G.model.ad (p.vectors a) x = 0) : x = 0 := by
  obtain ⟨c,rfl⟩ := h.plus a g.root _ hx
  rw [map_smul,p.vectors_eq g.root,Root.coroot_bracket _ g.root] at hk
  rw [(smul_eq_zero.mp hk).resolve_right (B.coroot_nonzero _ h.support g.high),zero_smul]

end Grade
end Flag.Data
end
end CharTwo.AffineGroup
