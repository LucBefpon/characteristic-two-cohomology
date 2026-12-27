import CharTwo.VertexOrbitRankArrows

/-!
# Rank formulas from the cascade arrows

Both rows admit the same square-zero rank argument. This file computes
the rank on the entire Lie algebra and equality of the Borel image in
terms of linear maps with the specified integral coefficients.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Module
namespace OrbitRank
variable {K V U W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [FiniteDimensional K U] [FiniteDimensional K W]

theorem shift (M : (U × W × U) →ₗ[K] V) (D : V →ₗ[K] V)
    (ψ : U →ₗ[K] W) (α : W →ₗ[K] U) (inj : Function.Injective M)
    (hm : ∀ z, D (M z) = M (0,ψ z.1,α z.2.1)) :
    finrank K (D.comp M).range = finrank K ψ.range + finrank K α.range := by
  let q : (U × W × U) →ₗ[K] U × W := (LinearMap.fst K U (W × U)).prod
    ((LinearMap.fst K W U).comp (LinearMap.snd K U (W × U)))
  have hs : Function.Surjective q := fun y => ⟨(y.1,y.2,0),rfl⟩
  have h : (D.comp M).ker = ((ψ.prodMap α).comp q).ker := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hm,LinearMap.mem_ker,←map_zero M,
      inj.eq_iff]
    change (0,ψ z.1,α z.2.1) = ((0 : U), (0 : W), (0 : U)) ↔
      (ψ z.1,α z.2.1) = ((0 : W), (0 : U))
    simp only [Prod.mk.injEq,true_and]
  rw [sameRank h,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs),
    LinearMap.range_prodMap,(ψ.range.prodEquiv α.range).finrank_eq,finrank_prod]

end OrbitRank
open CharTwo.Lattice
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
namespace Flag.Data
variable [CharP K 2] [Algebra.FiniteType K A]

variable {ψ : (d.cascade → K) →ₗ[K] (Fin F.rank → K)}
    {α : (Fin F.rank → K) →ₗ[K] (d.cascade → K)}

theorem CascadeArrows.group {n : G.Point K} (h : d.CascadeArrows ψ α) (r : d.RootRank)
    (e : d.Expansion) (hi : F.Implements n d.w₀.toLinearMap) (hn : n^2 = 1) :
    OrbitRank.Full (LinearMap.id + localAd n) (subgroupLie F.plus)
      (d.N + finrank K (ψ.comp α).range) := by
  have hh := longest_rank r e hi hn
  rw [h.longest r e hi hn,OrbitRank.sameRank (LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr F.T.orbitAxes_injective))] at hh
  exact hh

theorem CascadeArrows.cone {p : d.RootGroups} (h : d.CascadeArrows ψ α) (r : d.RootRank)
    (s : p.RootSpaces) (hx : G.rsq p.orbitSum = 0) :
    OrbitRank.Full (G.model.ad p.orbitSum) (subgroupLie F.plus)
      (d.N - d.cascade.card + (finrank K ψ.range + finrank K α.range)) := by
  let := G.finite_lie
  have dim : finrank K (d.offCascade → K) = d.N - d.cascade.card := by
    rw [finrank_pi,Fintype.card_coe,d.offCascade_card]
  have hc : d.cascade.card ≤ d.N := Finset.card_le_card d.recursion.subset
  have he : finrank K G.lie = finrank K d.OrbitBlock + 2 * finrank K (d.offCascade → K) := by
    rw [r.dimension,d.orbitBlock_dim,dim]
    omega
  have st (z : d.OrbitBlock) : G.model.ad p.orbitSum (p.orbitBlockFrame z) ∈
      p.orbitBlockFrame.range := ⟨_,(p.orbitSum_block s h z).symm⟩
  have hit (z : d.OrbitBlock) : ∃ b ∈ subgroupLie F.plus,
      G.model.ad p.orbitSum b = G.model.ad p.orbitSum (p.orbitBlockFrame z) := by
    refine ⟨_,p.orbitBlockFrame_positive z.1 z.2.1,?_⟩
    rw [p.orbitSum_block s h,p.orbitSum_block s h]
  have hh := OrbitRank.frame (G.model.ad p.orbitSum) (subgroupLie F.plus)
    p.orbitBlockFrame d.offSource (G.model.ad_sq p.orbitSum (G.model_zero _ hx)) he
    (p.orbitBlockFrame_injective s) st (p.orbitBlockFrame_orthogonal s) d.offSource_mem hit
  rwa [dim,OrbitRank.shift _ _ ψ α (p.orbitBlockFrame_injective s) (p.orbitSum_block s h)] at hh

end Flag.Data
end
end CharTwo.AffineGroup
