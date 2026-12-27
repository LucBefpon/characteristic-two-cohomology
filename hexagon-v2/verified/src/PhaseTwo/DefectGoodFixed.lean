import PhaseTwo.DefectGoodRoots

/-!
# Projection on the reduced involution orbit

The fixed Lie algebra is spanned by its toral part and paired root spaces.
This allows the full reduced centralizer to act on the weight components
of any of its invariant functions. The projection onto infinitesimal weight
zero is again invariant under the reduced centralizer, and in addition is
annihilated by every element of the fixed Lie algebra.
-/

namespace PhaseTwo.DefectGood

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open CharTwo.Extension.FixedVectorOrbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : G.Point K} {x : A} {v : G.lie} {p : d.RootGroups}

theorem weightProj_longest (himp : F.Implements n d.w₀.toLinearMap) (μ : F.P) (v : G.lie) :
    d.weightProj (d.w₀ μ) (localAd n v) = localAd n (d.weightProj μ v) := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hγ := d.weightProj_weight γ v
  have hn : F.T.Weight (d.w₀ γ) (localAd n (d.weightProj γ v)) := himp.adjoint hγ
  change d.weightProj _ (localAd n (d.weightProj γ v)) =
    localAd n (d.weightProj μ (d.weightProj γ v))
  by_cases h : μ = γ
  · rw [h,d.weightProj_same hn,d.weightProj_same hγ]
  rw [d.weightProj_other (fun he => h (d.w₀.injective he)) hn,
    d.weightProj_other h hγ,map_zero]

theorem fixed_toral_of_no_positive (hs : p.RootSpaces) (hrank : d.RootRank)
    (himp : F.Implements p.n d.w₀.toLinearMap) (hv : localAd p.n v = v)
    (hz : ∀ γ ∈ d.roots, d.weightProj γ v = 0) : v ∈ subgroupLie F.T.τ.range := by
  have h0 : v = d.weightProj 0 v := by
    apply sub_eq_zero.mp
    apply d.adSplit.zero_of_proj
    intro μ
    change d.weightProj μ _ = 0
    rw [map_sub]
    by_cases he : μ = 0
    · rw [he,d.weightProj_same (d.weightProj_weight _ _),sub_self]
    rw [d.weightProj_other he (d.weightProj_weight _ _),sub_zero]
    by_contra hn
    rcases hs.support μ he _ hn (d.weightProj_weight μ v) with h | h
    · exact hn (hz μ h)
    have ha := w0_opposes hs hrank (-μ) h
    rw [map_neg,neg_neg] at ha
    have hp := weightProj_longest himp μ v
    rw [hv,hz _ ha] at hp
    exact hn ((localAdEquiv p.n).injective (hp.symm.trans (map_zero _).symm))
  rw [h0]
  exact hrank.central _ (d.weightProj_weight _ _)

theorem fixed_mem (hs : p.RootSpaces) (hrank : d.RootRank)
    (himp : F.Implements p.n d.w₀.toLinearMap) (hv : localAd p.n v = v)
    (U : Submodule K G.lie)
    (ht : ∀ i : toralFixed F p.n, i.val ∈ U)
    (hr : ∀ γ ∈ d.roots, ∀ z, F.T.Weight γ z → z + localAd p.n z ∈ U) : v ∈ U := by
  have hn : p.n * p.n = 1 := by
    nth_rw 1 [← (hs.support.strong p).n_inv]
    exact inv_mul_cancel _
  let s := ∑ γ ∈ d.roots, (d.weightProj γ v + localAd p.n (d.weightProj γ v))
  have hfix : localAd p.n (v-s) = v-s := by
    rw [map_sub,hv]
    congr 1
    unfold s
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_add,← localAd_mul,hn,localAd_one,add_comm]
  have htor : v-s ∈ subgroupLie F.T.τ.range := by
    apply fixed_toral_of_no_positive hs hrank himp hfix
    intro μ hμ
    unfold s
    rw [map_sub,map_sum,sub_eq_zero]
    have hne (γ : F.P) (hγ : γ ∈ d.roots) :
        d.weightProj μ (localAd p.n (d.weightProj γ v)) = 0 := by
      have hw : F.T.Weight (d.w₀ γ) (localAd p.n (d.weightProj γ v)) :=
        himp.adjoint (d.weightProj_weight γ v)
      exact d.weightProj_other (by
        intro he
        exact hs.support.signed.asymmetric hμ (he.symm ▸ w0_opposes hs hrank γ hγ)) hw
    rw [Finset.sum_eq_single_of_mem μ hμ]
    · rw [map_add,hne μ hμ,add_zero,d.weightProj_same (d.weightProj_weight _ _)]
    · intro γ hγ h
      rw [map_add,hne γ hγ,d.weightProj_other h.symm (d.weightProj_weight _ _),zero_add]
  have hsU : s ∈ U := Submodule.sum_mem _ fun γ hγ => hr γ hγ _ (d.weightProj_weight _ _)
  exact sub_add_cancel v s ▸ U.add_mem (ht ⟨v-s,htor,hfix⟩) hsU

theorem stable_of_fixed (sep : G.separating) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (himp : F.Implements p.n d.w₀.toLinearMap) (hx : RightFixed p.n x)
    (hv : localAd p.n v = v) : Cartier.field G v ∈ (toralDiagonal sep d p.n).stableAt x := by
  apply fixed_mem hs hrank himp hv (((toralDiagonal sep d p.n).stableAt x).comap (Cartier.field G))
  · exact fun i => (toralDiagonal sep d p.n).stable_operator x i
  · exact fun _ hγ _ hz => paired_stable sep hs hnod hrank hex hw himp hγ hz hx

theorem proj_fixed (sep : G.separating) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (himp : F.Implements p.n d.w₀.toLinearMap) (hx : RightFixed p.n x) :
    RightFixed p.n ((toralDiagonal sep d p.n).proj 0 x) ∧
      ∀ v, localAd p.n v = v → Cartier.field G v ((toralDiagonal sep d p.n).proj 0 x) = 0 := by
  have h := fun (v : G.lie) (hv : localAd p.n v = v) =>
    stable_of_fixed sep hs hnod hrank hex hw himp hx hv
  refine ⟨?_,fun v hv => (h v hv).1⟩
  intro g hg
  have hg' : Commute p.n g := by
    have he : p.n * g = g * p.n⁻¹ := eq_mul_inv_of_mul_eq hg
    rw [(hs.support.strong p).n_inv] at he
    exact he
  have hstable (z : G.Point K) (hz : Commute p.n z) (i : toralFixed F p.n) :=
    h (localAd z i.val) (by rw [← localAd_mul,hz.eq,localAd_mul,i.property.2])
  apply (toralDiagonal sep d p.n).fixed_proj_zero x (G.regularR g) (hx g hg)
  · exact fun i => ⟨_,hstable g hg' i,Cartier.conjugate g i.val⟩
  · intro i
    refine ⟨_,hstable g⁻¹ hg'.inv_right i,fun y => ?_⟩
    rw [Cartier.conjugate,← localAd_mul,mul_inv_cancel,localAd_one]
    rfl

end
end PhaseTwo.DefectGood
