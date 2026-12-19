import CharTwo.VertexOrbitRankBlock

/-!
# The two integral arrows on the torus and cascade block

The bracket maps each positive line to the differential of the
corresponding coroot. The torus contributes the differential of the
cascade characters. The lower lines have zero image.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
namespace Flag.Data
variable [CharP K 2] [Algebra.FiniteType K A]

structure CascadeArrows (d : F.Data)
    (ψ : (d.cascade → K) →ₗ[K] (Fin F.rank → K))
    (α : (Fin F.rank → K) →ₗ[K] (d.cascade → K)) : Prop where
  psi : ∀ u, ψ u = ∑ i, u i • (fun j => (d.coroot i.val j : K))
  alpha : ∀ v i, α v i = ∑ j, (i.val j : K) * v j

variable {ψ : (d.cascade → K) →ₗ[K] (Fin F.rank → K)}
    {α : (Fin F.rank → K) →ₗ[K] (d.cascade → K)}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem CascadeArrows.torus (h : d.CascadeArrows ψ α) (u : d.cascade → K) :
    F.T.orbitAxes (ψ u) =
      ∑ i, u i • F.T.cocharacterTangent (d.coroot i.val) := by
  rw [h.psi,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  exact F.T.orbitAxes_integral (F.T.cocharacter_velocity (d.coroot i.val)).choose_spec.toral
    (F.T.cocharacter_velocity (d.coroot i.val)).choose_spec.pairing

theorem CascadeArrows.longest {n : G.Point K} (h : d.CascadeArrows ψ α) (r : d.RootRank)
    (e : d.Expansion) (hi : F.Implements n d.w₀.toLinearMap) (hn : n^2 = 1) :
    (LinearMap.id + localAd n).comp F.T.orbitAxes = F.T.orbitAxes.comp (ψ.comp α) := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,
    longest_expansion r e hi hn (F.T.orbitAxes_mem v),LinearMap.comp_apply,
    LinearMap.comp_apply,h.torus]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.alpha,F.T.orbitAxes_char]

namespace RootGroups
variable (p : d.RootGroups)

/-- The tangent of the lower-product arc expressed in the original Lie algebra. -/
def orbitSum : G.lie := ∑ i ∈ d.cascade, p.vectors i

omit [Algebra.FiniteType K A] in
theorem orbitSum_eq : p.orbitSum = ∑ i : d.cascade, (p.member i).minus.vector := by
  rw [orbitSum,←Finset.sum_attach d.cascade p.vectors,Finset.attach_eq_univ]
  exact Finset.sum_congr rfl fun i _ => p.vectors_eq (d.recursion.subset i.property)

theorem orbitSum_plus (h : p.RootSpaces) (i : d.cascade) :
    G.model.ad p.orbitSum (p.member i).plus.vector = (p.member i).corootTangent := by
  rw [p.orbitSum_eq,G.model.ad_symm,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [G.model.ad_symm,(p.member i).coroot_bracket (d.recursion.subset i.property)]
  intro j _ hji
  exact h.support.no_mix i.property j.property (Subtype.val_injective.ne (Ne.symm hji))
    (by decide : (1:ℤ) ≠ 0) (by decide : (-1:ℤ) ≠ 0)
    (by rw [one_smul,neg_one_smul]
        exact (p.member i).plus.vector_weight.ad (p.member j).minus.vector_weight)

theorem orbitSum_minus (h : p.RootSpaces) (i : d.cascade) :
    G.model.ad p.orbitSum (p.member i).minus.vector = 0 := by
  rw [p.orbitSum_eq,G.model.ad_symm,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hji : j = i
  · subst j
    apply Subtype.ext
    rw [G.model_ad,twice K]
    rfl
  exact h.support.no_mix i.property j.property (Subtype.val_injective.ne (Ne.symm hji))
    (by decide : (-1:ℤ) ≠ 0) (by decide : (-1:ℤ) ≠ 0)
    (by rw [neg_one_smul,neg_one_smul]
        exact (p.member i).minus.vector_weight.ad (p.member j).minus.vector_weight)

theorem orbitSum_psi (h : p.RootSpaces) (e : d.CascadeArrows ψ α)
    (u : d.cascade → K) : G.model.ad p.orbitSum (p.orbitPlus u) = F.T.orbitAxes (ψ u) := by
  rw [orbitPlus,Fintype.linearCombination_apply,map_sum,e.torus]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,p.orbitSum_plus h]
  congr 1
  have he := F.T.orbitAxes_integral (p.member i).coroot_mem (p.member i).coroot_pair
  exact he.symm.trans (F.T.orbitAxes_integral
    (F.T.cocharacter_velocity (d.coroot i.val)).choose_spec.toral
    (F.T.cocharacter_velocity (d.coroot i.val)).choose_spec.pairing)

theorem orbitSum_alpha (e : d.CascadeArrows ψ α) (v : Fin F.rank → K) :
    G.model.ad p.orbitSum (F.T.orbitAxes v) = p.orbitMinus (α v) := by
  rw [p.orbitSum_eq,G.model.ad_symm,map_sum,orbitMinus,Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.T.tangent_ad (F.T.orbitAxes_mem v) (p.member i).minus.vector_weight,
    F.T.dChar_neg (F.T.orbitAxes_mem v),F.T.orbitAxes_char,e.alpha,
    neg_eq_of_add_eq_zero_left (twice K _)]

theorem orbitSum_block (h : p.RootSpaces) (e : d.CascadeArrows ψ α) (z : d.OrbitBlock) :
    G.model.ad p.orbitSum (p.orbitBlockFrame z) =
      p.orbitBlockFrame (0,ψ z.1,α z.2.1) := by
  rw [p.orbitBlockFrame_apply,p.orbitBlockFrame_apply,map_add,map_add,
    p.orbitSum_psi h e,p.orbitSum_alpha e]
  have hz : G.model.ad p.orbitSum (p.orbitMinus z.2.2) = 0 := by
    rw [orbitMinus,Fintype.linearCombination_apply,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,p.orbitSum_minus h,smul_zero]
  rw [hz,add_zero]
  change _ = p.orbitPlus 0 + _ + _
  rw [map_zero,zero_add]

end RootGroups
end Flag.Data
end
end CharTwo.AffineGroup
