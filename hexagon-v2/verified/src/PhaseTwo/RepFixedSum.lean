import PhaseTwo.RepObstruction

/-!
# Weight decomposition of fixed tangent vectors

Only one summand per two-element Weyl orbit is needed. This proof
works for a general involution in the torus normalizer.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

theorem normalizer_projection {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (d : F.Data) (a : F.P) (v : G.lie) :
    d.weightProj (w a) (localAd n v) = localAd n (d.weightProj a v) := by
  conv_lhs => rw [← d.adSplit.sum_proj v,map_sum,map_sum]
  rw [Finset.sum_eq_single a]
  · exact d.weightProj_same (hn.adjoint (d.weightProj_weight a v))
  · intro b _ hne
    have h : F.T.Weight (w b) (localAd n (d.weightProj b v)) :=
      hn.adjoint (d.weightProj_weight b v)
    exact d.weightProj_other (fun he => hne (w.injective he.symm)) h
  · intro ha
    have he : d.weightProj a v = 0 := d.adSplit.zero_outside ha
    change d.weightProj (w a) (localAd n (d.weightProj a v)) = 0
    rw [he,map_zero,map_zero]

theorem weight_sum (r : d.RootRank) (v : G.lie) :
    d.weightProj 0 v + ∑ a ∈ d.signedRoots, d.weightProj a v = v := by
  let s := insert (0 : F.P) d.signedRoots
  have h0 : (0 : F.P) ∉ d.signedRoots := fun h => d.signedRoot_ne ⟨0,h⟩ rfl
  rw [← Finset.sum_insert h0 (f := fun i => d.weightProj i v)]
  calc ∑ a ∈ s, d.weightProj a v
      = ∑ a ∈ s ∪ d.adSplit.support v, d.weightProj a v :=
          Finset.sum_subset Finset.subset_union_left fun _ _ h => weightProj_eq_zero_outside r h v
    _ = ∑ a ∈ d.adSplit.support v, d.weightProj a v :=
          (Finset.sum_subset Finset.subset_union_right fun _ _ h => d.adSplit.zero_outside h).symm
    _ = v := d.adSplit.sum_proj v

theorem fixed_sum (r : d.RootRank) {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hw : WeylInvolution d w) (hn : F.Implements n w.toLinearMap)
    {v : G.lie} (hv : localAd n v = v) :
    d.weightProj 0 v + ((∑ a ∈ movedOrbits d w, diffOp n (d.weightProj a v)) +
      ∑ a ∈ fixedRoots d w, d.weightProj a v) = v := by
  have hdisj : Disjoint (movedRoots d w) (fixedRoots d w) := by
    rw [Finset.disjoint_left]
    intro a hm hf
    exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hf).2
  have hunion : movedRoots d w ∪ fixedRoots d w = d.signedRoots := by
    ext a
    simp only [movedRoots,fixedRoots,Finset.mem_union,Finset.mem_filter]
    by_cases h : w a = a <;> simp [h]
  have hsum := weight_sum r v
  rw [← hunion,Finset.sum_union hdisj,movedRoots_eq_union_movedOrbits d hw.involutive hw.signed_mem,
    Finset.sum_union (movedOrbits_disjoint_image d hw.involutive),Finset.sum_image w.injective.injOn,
    ← Finset.sum_add_distrib] at hsum
  refine Eq.trans ?_ hsum
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  rw [diffOp_apply,← normalizer_projection hn,hv]

theorem fixed_induction (r : d.RootRank) {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hw : WeylInvolution d w) (hn : F.Implements n w.toLinearMap)
    (M : Submodule K G.lie)
    (ht : ∀ v ∈ subgroupLie F.T.τ.range, localAd n v = v → v ∈ M)
    (hm : ∀ a ∈ d.signedRoots, ∀ v, F.T.Weight a v → diffOp n v ∈ M)
    (hf : ∀ a ∈ fixedRoots d w, ∀ v, F.T.Weight a v → v ∈ M)
    {v : G.lie} (hv : localAd n v = v) : v ∈ M := by
  rw [← fixed_sum r hw hn hv]
  apply M.add_mem
  · apply ht _ (r.central _ (d.weightProj_weight 0 v))
    rw [← normalizer_projection hn,map_zero,hv]
  apply M.add_mem
  · apply M.sum_mem
    intro a ha
    exact hm a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 _ (d.weightProj_weight a v)
  apply M.sum_mem
  intro a ha
  exact hf a ha _ (d.weightProj_weight a v)


end PhaseTwo.Rep
