import PhaseTwo.ManuscriptEarlyLongBands
import PhaseTwo.ManuscriptEarlyLongIntersection

/-! # Weights of the residual Lie algebra -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open CharTwo.Lattice
variable {a : r.F.P} {x : G.lie}

theorem Frame.V_test {U : Submodule K G.lie}
    (h : ∀ a, r.w a = a → ∀ x ∈ r.V, r.F.T.Weight a x → x ≠ 0 → x ∈ U) :
    r.V ≤ U := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨D,dM,ρ,hρ,p,b⟩ := r.embed.base r.red r.redM r.d r.hn r.hi r.anti
  change v ∈ U.comap r.ι.tangent
  apply dM.weightProj_induction
  intro c
  by_cases hc : dM.weightProj c v = 0
  · rw [hc]
    exact Submodule.zero_mem _
  obtain ⟨a,⟨_,ha,hw⟩,_⟩ := r.embed.full_weight r.d p r.anti b.placement
    (M.separating_of_smooth r.redM.smooth) (dM.weightProj_weight c v) hc
  exact h a ((r.anti.kernel a).mp ha) _ ⟨_,rfl⟩ hw
    (fun hz => hc (r.ι.inj_tangent r.embed.closed (hz.trans (map_zero _).symm)))

theorem Frame.V_proj (a : r.F.P) (hx : x ∈ r.V) : r.d.weightProj a x ∈ r.V := by
  change x ∈ r.V.comap (r.d.weightProj a)
  refine r.V_test (fun b _ y hy hw _ => ?_) hx
  rw [Submodule.mem_comap]
  by_cases ha : a = b
  · exact (r.d.weightProj_same (ha.symm ▸ hw)).symm ▸ hy
  · rw [r.d.weightProj_other ha hw]
    exact Submodule.zero_mem _

theorem Frame.V_fixed (hx : x ∈ r.V) (hw : r.F.T.Weight a x) (hn : x ≠ 0) :
    r.w a = a := by
  obtain ⟨v,rfl⟩ := hx
  have ht := r.embed.central_weight (M.separating_of_smooth r.redM.smooth) v
  exact (r.anti.kernel a).mp (proj_restrict r.d r.hs ht
    (show r.d.weightProj a _ ≠ 0 by rwa [r.d.weightProj_same hw]))

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.fixed_pair (ha : r.w a = a) (i : r.I) :
    pair a (r.d.coroot i.val) = 0 := by
  have h := congrArg (fun b => pair b (r.d.coroot i.val)) (r.hc.expand a)
  rw [ha,sub_self,zero_pair,← Finset.sum_attach r.C,sum_pair,Finset.sum_eq_single i] at h
  · rw [smul_pair,r.two] at h
    omega
  · intro j _ hj
    rw [smul_pair,r.orth hj,mul_zero]
  · exact fun hh => (hh (Finset.mem_univ _)).elim

theorem Frame.H_central (c : r.L) (hx : x ∈ r.V) : G.model.ad (r.H c) x = 0 := by
  change x ∈ (G.model.ad (r.H c)).ker
  refine r.V_test (fun a ha v _ hw _ => ?_) hx
  rw [LinearMap.mem_ker,r.F.T.tangent_ad (r.H_toral c) hw,r.H_char]
  simp only [r.fixed_pair ha,Int.cast_zero,mul_zero,Finset.sum_const_zero,zero_smul]

theorem Frame.D_central {y : G.lie} (hy : y ∈ r.D) (hx : x ∈ r.V) :
    G.model.ad y x = 0 := by
  rw [← r.intersection] at hy
  obtain ⟨c,rfl⟩ := hy.1
  exact r.H_central c hx

end
end PhaseTwo.Manuscript.Long
