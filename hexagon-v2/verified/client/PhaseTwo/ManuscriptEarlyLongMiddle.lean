import PhaseTwo.ManuscriptEarlyLongMetric
import PhaseTwo.ManuscriptEarlyLongDecompose

/-! # Squares of middle spaces and commutation between partners -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

open scoped Classical
variable {a b : r.F.P} {i j : r.I} {x y : G.lie}

theorem Frame.mid_opposite_pos (ha : r.mid i a) (hp : a ∈ r.d.roots)
    (hx : r.F.T.Weight a x) (hy : r.F.T.Weight (-a) y) :
    G.model.ad x y ∈ K ∙ r.axis i := by
  obtain ⟨c,rfl⟩ := r.spaces.plus _ hp _ hx
  obtain ⟨e,rfl⟩ := r.spaces.minus _ hp _ hy
  rw [map_smul,G.model.ad_symm,map_smul,(r.p.root a hp).coroot_bracket hp,r.same_axis ha hp]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem Frame.mid_opposite (ha : r.mid i a)
    (hx : r.F.T.Weight a x) (hy : r.F.T.Weight (-a) y) :
    G.model.ad x y ∈ K ∙ r.axis i := by
  rcases (r.d.mem_signedRoots _).mp (r.mid_signed ha) with hp|hp
  · exact r.mid_opposite_pos ha hp hx hy
  rw [G.model.ad_symm]
  exact r.mid_opposite_pos (r.mid_neg ha) hp hy (by rwa [neg_neg])

theorem Frame.mid_bracket (hx : x ∈ r.Middle i) (hy : y ∈ r.Middle i) :
    G.model.ad x y ∈ K ∙ r.axis i := by
  refine r.band_ad hx hy fun a ha b hb u v hu hv hu' _ => ?_
  by_cases he : a = b
  · subst b
    obtain ⟨c,rfl⟩ := r.same_line (r.mid_ne ha) hu hu' hv
    rw [map_smul,self_bracket,smul_zero]
    exact Submodule.zero_mem _
  by_cases hn : a = -b
  · rw [G.model.ad_symm]
    exact r.mid_opposite hb hv (hn ▸ hu)
  rw [r.perp (r.mid_signed ha) (r.mid_signed hb) (r.mid_perp ha hb he hn) hu hv]
  exact Submodule.zero_mem _

theorem Frame.mid_square (hx : x ∈ r.Middle i) : G.rsq x ∈ K ∙ r.axis i := by
  refine r.band_square hx (fun _ hu _ hv => r.mid_bracket hu hv) (fun _ ha _ hv _ => ?_)
  rw [r.root_square (r.mid_ne ha) hv]
  exact Submodule.zero_mem _

omit [Algebra.FiniteType K A] in
theorem Frame.axis_range (i : r.I) : K ∙ r.axis i ≤ r.H.range := by
  rw [Submodule.span_singleton_le_iff_mem]
  refine ⟨Pi.single i 1,?_⟩
  rw [r.H_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_smul]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem Frame.mid_comm (x y : G.lie) (hij : i ≠ j) :
    G.model.ad (r.proj i x) (r.proj j y) = 0 := by
  have hx := r.lower_layer i (r.lowering_mem i x)
  have hy := r.lower_layer j (r.lowering_mem j y)
  have hh {k : ℤ} {u : G.lie} (hu : u ∈ r.layer i k) (hk : k = 2 ∨ k = -2) :
      G.model.ad u (r.proj j y) = 0 := by
    rw [← r.lowering_eq,G.model.ad_ad,r.mutual hu (r.high_layer j) hij hk (.inl rfl),
      r.mutual hu hy hij hk (.inr rfl),map_zero,G.model.ad_symm 0,map_zero,add_zero]
  rw [G.model.ad_symm,← r.lowering_eq i x,G.model.ad_ad,
    G.model.ad_symm (r.proj j y) (r.high i),hh (r.high_layer i) (.inl rfl),
    G.model.ad_symm (r.proj j y),hh hx (.inr rfl),map_zero,G.model.ad_symm 0,map_zero,add_zero]

end
end PhaseTwo.Manuscript.Long
