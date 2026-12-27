import PhaseTwo.ManuscriptEarlyLongIntersection
import ExtensionA204.OrbitAndOrdinary

/-! # The two end spaces have the printed total dimension -/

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

/-- The unused negative coefficients form a cokernel. The cancelling
positive coefficients form the kernel of the coroot tangent map. -/
abbrev Frame.Ends := (r.L ⧸ r.Cmap.range) × r.H.ker

theorem Frame.end_dimension : Module.finrank K r.Ends = r_w r.w - a_w r.w := by
  have h := (OrbitLattice.rank_sum_iff r.Cmap r.H).mpr r.kernel_le
  rw [← r.D_eq] at h
  have hm : r.D₀.map r.ι.tangent = r.D := by
    rw [D₀,defect,Submodule.map_comap_eq,inf_eq_right.mpr r.D_le]
  have hd := defect_size r.rank r.hn r.hi r.embed
  rw [(Submodule.equivMapOfInjective r.ι.tangent (r.ι.inj_tangent r.embed.closed)
    r.D₀).finrank_eq,hm] at hd
  have hr : Module.finrank K r.L = r_w r.w := by
    change Module.finrank K (↥r.C → K) = _
    rw [Module.finrank_pi,Fintype.card_coe]
    exact CharTwo.ExtensionA204.OrbitAndOrdinary.cascade_card_eq_r_w r.hc
  have hh := r.H.finrank_range_add_finrank_ker
  have hc := r.Cmap.range.finrank_quotient_add_finrank
  change Module.finrank K ((r.L ⧸ r.Cmap.range) × r.H.ker) = _
  rw [Module.finrank_prod]
  omega

def Frame.endEquiv : r.Ends ≃ₗ[K] (Fin (r_w r.w - a_w r.w) → K) :=
  Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by rw [r.end_dimension,Module.finrank_pi,Fintype.card_fin]))

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Frame.V_square {v : G.lie} (hv : v ∈ r.V) : G.rsq v ∈ r.V := by
  obtain ⟨z,rfl⟩ := hv
  exact ⟨M.rsq z,r.ι.tangent_sq z⟩

omit [Algebra.FiniteType K B] in
theorem Frame.H_square (c : r.L) : G.rsq (r.H c) = r.H (fun i => (c i)^2) := by
  rw [r.H_apply,r.H_apply,square_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_square_smul,axis,Root.coroot_square]
  intro i j _
  rw [map_smul,G.model.ad_symm,map_smul]
  have hw := r.F.T.tangent_weight_zero (r.root i).coroot_mem
  rw [(r.root j).coroot_orthogonal (Lattice.zero_pair _) hw,smul_zero,smul_zero]

theorem Frame.D_square {x : G.lie} (hx : x ∈ r.D) : G.rsq x ∈ r.D := by
  rw [← r.intersection] at hx ⊢
  obtain ⟨c,rfl⟩ := hx.1
  exact ⟨⟨_,(r.H_square c).symm⟩,r.V_square hx.2⟩

end
end PhaseTwo.Manuscript.Long
