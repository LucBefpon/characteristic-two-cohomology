import PhaseTwo.ManuscriptEarlyLongMiddle
import PhaseTwo.ManuscriptEarlyLongEnds

/-! # Components of the restricted square in the residual Lie algebra -/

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
variable {i : r.I} {x y : G.lie}

theorem Frame.sum_squares (x : G.lie) :
    G.rsq x = G.rsq (r.single x) + ∑ i, G.rsq (r.proj i x) +
      ∑ i, G.model.ad (r.single x) (r.proj i x) := by
  conv_lhs => rw [r.decompose x]
  rw [lie_square_sum,square_sum (fun i => r.proj i x) (fun _ _ h => r.mid_comm x x h),map_sum]

variable [Algebra.FiniteType K B]

theorem Frame.square_error (hx : x ∈ r.V) :
    (∑ i, G.rsq (r.proj i x)) ∈ r.D := by
  rw [← r.intersection]
  exact Submodule.sum_mem _ fun i _ =>
    ⟨r.axis_range i (r.mid_square (r.proj_mem i x)),r.V_square (r.V_preserved hx i)⟩

theorem Frame.single_error (hx : x ∈ r.V) :
    G.rsq (r.single x) - r.single (G.rsq x) ∈ r.D := by
  have he := r.square_error hx
  rw [r.sum_squares x,map_add,map_add,r.single_plain (r.plain_square (r.single_mem hx)),
    r.single_plain (r.toral_plain (r.D_toral he)),map_sum,
    Finset.sum_eq_zero (fun i _ => r.single_mid
      (r.shift_intertwines (r.V_single hx) (r.single_mem hx) i x)),add_zero,
    sub_add_eq_sub_sub,sub_self,zero_sub]
  exact Submodule.neg_mem _ he

theorem Frame.proj_square (hx : x ∈ r.V) (i : r.I) :
    r.proj i (G.rsq x) = G.model.ad (r.single x) (r.proj i x) := by
  have he := r.square_error hx
  have hm (j : r.I) := r.shift_intertwines (r.V_single hx) (r.single_mem hx) j x
  rw [r.sum_squares x,map_add,map_add,r.proj_plain (r.plain_square (r.single_mem hx)),
    r.proj_plain (r.toral_plain (r.D_toral he)),zero_add,zero_add,map_sum,Finset.sum_eq_single i]
  · exact r.proj_same (hm i)
  · exact fun j _ h => r.proj_other (hm j) (Ne.symm h)
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem Frame.lowering_square (hx : x ∈ r.V) (i : r.I) :
    r.lowering i (G.rsq x) = G.model.ad (r.single x) (r.lowering i x) := by
  apply sub_eq_zero.mp
  apply r.raise_inj ((r.Lower i).sub_mem (r.lowering_mem i _)
    (r.plain_lower (r.single_mem hx) (r.lowering_mem i x)))
  rw [map_sub,r.lowering_eq,r.proj_square hx,← r.V_raise (r.V_single hx),
    r.lowering_eq,sub_self]

omit [Algebra.FiniteType K B] in
theorem Frame.lowering_plain (hx : x ∈ r.Plain) (i : r.I) : r.lowering i x = 0 :=
  r.raise_inj (r.lowering_mem i x) ((r.lowering_eq _ _).trans (r.proj_plain hx i))

end
end PhaseTwo.Manuscript.Long
