import PhaseTwo.ManuscriptEarlyLongProjection
import PhaseTwo.ManuscriptEarlyLongActions

/-! # Splitting off all middle lines in the residual Lie algebra -/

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
variable {a : r.F.P} {x : G.lie} {i j : r.I}

def Frame.single : G.lie →ₗ[K] G.lie := LinearMap.id - ∑ i, r.proj i

theorem Frame.single_eq (x : G.lie) : r.single x = x - ∑ i, r.proj i x := by
  rw [single,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply]

theorem Frame.decompose (x : G.lie) : x = r.single x + ∑ i, r.proj i x := by
  rw [r.single_eq,sub_add_cancel]

theorem Frame.single_proj (i : r.I) (x : G.lie) : r.proj i (r.single x) = 0 := by
  rw [r.single_eq,map_sub,map_sum,Finset.sum_eq_single i]
  · rw [r.proj_same (r.proj_mem i x),sub_self]
  · exact fun j _ h => r.proj_other (r.proj_mem j x) (Ne.symm h)
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem Frame.single_mid (hx : x ∈ r.Middle i) : r.single x = 0 := by
  rw [r.single_eq,Finset.sum_eq_single i]
  · rw [r.proj_same hx,sub_self]
  · exact fun j _ h => r.proj_other hx h
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem Frame.single_plain (hx : x ∈ r.Plain) : r.single x = x := by
  rw [r.single_eq,Finset.sum_eq_zero (fun i _ => r.proj_plain hx i),sub_zero]

variable [Algebra.FiniteType K B]

theorem Frame.V_preserved (hx : x ∈ r.V) (i : r.I) : r.proj i x ∈ r.V := by
  rw [proj,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun a _ => r.V_proj a hx

theorem Frame.V_single (hx : x ∈ r.V) : r.single x ∈ r.V := by
  rw [r.single_eq]
  exact Submodule.sub_mem _ hx (Submodule.sum_mem _ fun i _ => r.V_preserved hx i)

theorem Frame.single_mem (hx : x ∈ r.V) : r.single x ∈ r.Plain := by
  intro a ha
  by_contra hn
  have he := r.V_fixed (r.V_proj a (r.V_single hx)) (r.d.weightProj_weight a _) hn
  refine ha ⟨he,fun i hi => hn ?_⟩
  have hh := r.proj_coord i a (r.single x)
  rw [r.single_proj,map_zero,ite_eq_left hi] at hh
  exact hh.symm

theorem Frame.shift_intertwines (hx : x ∈ r.V) (hp : x ∈ r.Plain) (i : r.I) (y : G.lie) :
    G.model.ad x (r.proj i y) ∈ r.Middle i := by
  rw [← r.lowering_eq,r.V_raise hx]
  exact r.raise_mem (r.plain_lower hp (r.lowering_mem i y))

end
end PhaseTwo.Manuscript.Long
