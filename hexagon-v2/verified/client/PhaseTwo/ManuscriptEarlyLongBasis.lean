import PhaseTwo.ManuscriptEarlyLongDisjoint

/-! # Surjectivity onto the residue and assembly of the slice -/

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

open CharTwo.Local

theorem Frame.rep_gen : (G.model.ad r.y).ker ≤ orbitImage r.y ⊔ r.rep.range := by
  let := G.finite_lie
  let := M.finite_lie
  let N := G.model.central r.y (G.model_zero _ r.hy)
  have hr : r.rep.range ≤ N.kernel := by
    rintro _ ⟨w,rfl⟩
    exact r.rep_ker w
  have hi := N.represent_inj r.rep hr r.rep_disj
  have hfin : Module.finrank K r.W = Module.finrank K N.Residue := by
    obtain ⟨e⟩ := residue_space r.red r.d r.redM r.hn r.hi r.anti r.embed r.y r.hy
      (lie_differential_rank r.spaces r.rank.central r.nd r.hw r.hc)
    exact e.finrank_eq.symm
  have ho := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi
  intro x hx
  let v : N.kernel := ⟨x,hx⟩
  obtain ⟨w,he⟩ := ho (N.inside.mkQ v)
  rw [N.represent_apply] at he
  have hz := (N.mk_zero (v - ⟨r.rep w,hr ⟨w,rfl⟩⟩)).mp (by rw [map_sub,he,sub_self])
  exact Submodule.mem_sup.mpr ⟨x - r.rep w,hz,r.rep w,⟨w,rfl⟩,sub_add_cancel _ _⟩

variable {d : ℕ} (e : Module.Basis (Fin d) K r.W)

theorem Frame.blocks : Blocks r.m r.block r.hy (PhaseTwo.Manuscript.Bar.law r.product e) where
  initial := r.y_eq.symm
  central w i := by rw [r.H_eq];exact r.V_axis (r.m_mem w) i
  error w := by
    have h := r.m_square w
    rw [r.H_apply] at h
    simp only [r.H_eq]
    exact h
  end_zero w := by
    have h := r.b_ker w
    rw [r.H_apply] at h
    simp only [r.H_eq]
    exact h
  end_cycle w i := congrFun (r.b_sq w) i
  lower_cycle w i := r.lower_cycle i w
  upper_cycle w i := r.upper_cycle i w
  low_square w i := r.layer_square (r.L_mem i w) (.inr rfl)
  top_square w i := by
    rw [r.U_eq]
    exact r.layer_square (r.up_layer (r.L_mem i w)) (.inl rfl)
  mixed w i := r.block_mixed i w
  separated w i j hij a b c d := by
    rw [r.U_eq,r.U_eq]
    exact r.separate (r.L_mem i w) (r.L_mem j w) hij a b c d
  ker := r.rep_ker
  disj := r.rep_disj
  gen := r.rep_gen

end
end PhaseTwo.Manuscript.Long
