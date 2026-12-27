import PhaseTwo.ManuscriptOrbitJetImage

/-!
# Fixed and exchanged roots in the obstruction calculation

Modulo the reduced stabilizer and the moving kernel, the second-order
obstruction leaves at most one direction for each root in Ω. The square
root in the coefficient comparison uses the algebraically closed field.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {a : F.P} {x : G.lie}
    {p : d.RootGroups} {β : ↥(Omega d w) → (diffOp n).ker}
    {M : Submodule K G.lie}

theorem fixed_root_mem (hs : p.RootSpaces) (hd : d.NoDouble)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ha : a ∈ fixedRoots d w) (hx : F.T.Weight a x) : x ∈ subgroupLie (central n) := by
  have aux {j : F.P} (hj : j ∈ fixedRoots d w) (q : F.Parameter j) (hq : q.vector ≠ 0)
      (hwt : F.T.Weight j x) : x ∈ subgroupLie (central n) := by
    obtain ⟨c,rfl⟩ := hs.multiple (d.signedRoot_ne ⟨j,(Finset.mem_filter.mp hj).1⟩)
      q.vector_weight hq hwt
    apply Submodule.smul_mem
    exact q.vector_in fun t => Subgroup.mem_centralizer_singleton_iff.mpr
      (mul_inv_eq_iff_eq_mul.mp (fixed_parameter_commutes hs hd hn hi hj q t)).symm
  rcases (d.mem_signedRoots _).mp (Finset.mem_filter.mp ha).1 with hp|hm
  · exact aux ha (p.root a hp).plus (hs.plus_nonzero hp) hx
  exact aux (j := - -a) (by rwa [neg_neg]) (p.root (-a) hm).minus (hs.minus_nonzero hm)
    (by rwa [neg_neg])

theorem compare_obs (red : G.Reductive) (hi : n^2 = 1)
    (v u : (diffOp n).ker) (c : K) (he : obsMap red.smooth hi v = c • obsMap red.smooth hi u)
    (hm : subgroupLie (central n) ≤ M) (hu : u.val ∈ M) : v.val ∈ M := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  have hz : obsMap red.smooth hi (v + t • u) = 0 := by
    rw [obsMap_add,obsMap_smul,ht,he]
    rw [← add_smul,CharTwo.add_self_eq_zero,zero_smul]
  have h : v.val + t • u.val ∈ M := hm ((obs_zero_iff red hi _).mp hz)
  have hv := M.sub_mem h (M.smul_mem t hu)
  rwa [add_sub_cancel_right] at hv

theorem exchanged_mem (red : G.Reductive) (hs : p.RootSpaces) (hd : d.NoDouble)
    (hw : WeylInvolution d w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hβ : ∀ i, ∃ c : K, c ≠ 0 ∧ obsMap red.smooth hi (β i) =
      c • Submodule.Quotient.mk (p := (diffOp n).range) (rootVec p i.val))
    (hm : movingSum F n ≤ M) (hv : ∀ i, (β i).val ∈ M)
    (ha : a ∈ d.signedRoots) :
    diffOp n (rootVec p a) ∈ M := by
  let v : (diffOp n).ker := ⟨diffOp n (rootVec p a),diffOp_sq_zero hi _⟩
  by_cases he : w a = -a
  · have hx := moving_weight red hn hi he (rootVec_weight hs.support.signed p ha)
    have hy := moving_weight red hn hi (show w (w a) = -(w a) from by
      rw [hw.involutive a,he,neg_neg]) (hn.adjoint (rootVec_weight hs.support.signed p ha))
    exact hm (Submodule.mem_sup_right ⟨Submodule.add_mem _ hx hy,v.property⟩)
  obtain ⟨c,_,_,hobs⟩ := obsMap_exchanged_root red.smooth hs hw hn hi ha
  let u := G.model.ad (rootVec p a) (rootVec p (w a))
  have h₁ : obsMap red.smooth hi v = Submodule.Quotient.mk (c • u) := hobs
  by_cases hz : u = 0
  · rw [hz,smul_zero] at h₁
    exact hm (Submodule.mem_sup_left ((obs_zero_iff red hi v).mp h₁))
  have hne : a + w a ≠ 0 := fun h => he (eq_neg_of_add_eq_zero_right h)
  have hu : F.T.Weight (a+w a) u := (rootVec_weight hs.support.signed p ha).ad
    (rootVec_weight hs.support.signed p (hw.signed_mem ha))
  have hr := (d.mem_signedRoots _).mpr (hs.support _ hne _ hz hu)
  have hf : a + w a ∈ fixedRoots d w := Finset.mem_filter.mpr
    ⟨hr,by rw [map_add,hw.involutive a,add_comm]⟩
  let i : ↥(Omega d w) := ⟨_,(mem_Omega_iff_ad_ne_zero hs hd hw hf).mpr ⟨a,ha,rfl,hz⟩⟩
  obtain ⟨b,hb,hobs'⟩ := hβ i
  obtain ⟨r,hr'⟩ := hs.multiple hne (rootVec_weight hs.support.signed p hr)
    (rootVec_ne hs hr) hu
  apply compare_obs red hi v (β i) ((c*r)/b) _ (le_sup_left.trans hm) (hv i)
  change obsMap red.smooth hi (β i) = b • Submodule.Quotient.mk (p := (diffOp n).range)
    (rootVec p (a + w a)) at hobs'
  rw [h₁,hobs',smul_smul,div_mul_cancel₀ _ hb,hr',smul_smul,Submodule.Quotient.mk_smul]

theorem kernel_span [IsDomain A] (red : G.Reductive) (r : d.RootRank) (hd : d.NoDouble)
    (hw : WeylInvolution d w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hβ : ∀ i, ∃ c : K, c ≠ 0 ∧ obsMap red.smooth hi (β i) =
      c • Submodule.Quotient.mk (p := (diffOp n).range) (rootVec (r.rootGroups hd) i.val))
    (hm : movingSum F n ≤ M) (hv : ∀ i, (β i).val ∈ M) :
    (diffOp n).ker ≤ M := by
  let p := r.rootGroups hd
  have hs : p.RootSpaces := r.spaces hd
  intro v h
  apply fixed_induction r hw hn M _ _ _ ((mem_diff_kernel n v).mp h)
  · intro u hu hf
    exact hm (Submodule.mem_sup_right
      ⟨Hull.lie_le (moving_data red d hn ((invol_iff _).mp hi)).2.2.1 hu,
        (mem_diff_kernel _ _).mpr hf⟩)
  · intro a ha x hx
    obtain ⟨c,rfl⟩ := hs.multiple (d.signedRoot_ne ⟨a,ha⟩)
      (rootVec_weight hs.support.signed p ha) (rootVec_ne hs ha) hx
    rw [map_smul]
    exact M.smul_mem c (exchanged_mem red hs hd hw hn hi hβ hm hv ha)
  exact fun _ ha _ hx => hm (Submodule.mem_sup_left (fixed_root_mem hs hd hn hi ha hx))

end PhaseTwo.ManuscriptOrbit
