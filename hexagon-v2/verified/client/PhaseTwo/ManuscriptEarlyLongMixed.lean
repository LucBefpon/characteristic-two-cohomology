import PhaseTwo.ManuscriptEarlyLongUp
import PhaseTwo.ManuscriptEarlyLongMiddle

/-! # The correction term for one partner is a multiple of its coroot tangent -/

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

open CharTwo.Lattice
variable {i : r.I} {x y : G.lie}

theorem Frame.mid_axis (hx : x ∈ r.Middle i) : G.model.ad (r.axis i) x = 0 := by
  change x ∈ (G.model.ad (r.axis i)).ker
  refine r.test (fun _ h _ hw _ => ?_) hx
  exact (r.root i).coroot_orthogonal (r.mid_pair h i) hw

theorem Frame.mixed (hx : x ∈ r.Lower i) (c : K) :
    G.model.ad (x + c • r.low i) (r.shiftUp i (x + c • r.low i)) ∈ K ∙ r.axis i := by
  have hu := r.raise_mem hx
  have hv : x + c • r.low i ∈ r.layer i (-2) :=
    Submodule.add_mem _ (r.lower_layer i hx) (Submodule.smul_mem _ _ (r.low_layer i))
  rw [r.path_square hv,map_add,map_smul,G.model.ad_symm _ (r.low i),r.axis_eq,
    lie_square_sum,lie_square_smul,map_smul,G.model.ad_symm _ (r.axis i),r.mid_axis hu,
    smul_zero,add_zero,(r.root i).coroot_square]
  exact Submodule.add_mem _ (r.mid_square hu)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem Frame.separate
    {j : r.I} (hx : x ∈ r.layer i (-2)) (hy : y ∈ r.layer j (-2))
    (hij : i ≠ j) (a b c d : K) :
    G.model.ad (a • x + b • r.shiftUp i x) (c • y + d • r.shiftUp j y) = 0 := by
  have hz {v : G.lie} {k : ℤ} (hv : v ∈ r.layer j k) (hk : k = 2 ∨ k = -2) :
      G.model.ad (a • x + b • r.shiftUp i x) v = 0 := by
    rw [G.model.ad_symm,map_add,map_smul,map_smul,G.model.ad_symm v x,
      G.model.ad_symm v,r.mutual hx hv hij (.inr rfl) hk,
      r.mutual (r.up_layer hx) hv hij (.inl rfl) hk,smul_zero,smul_zero,zero_add]
  rw [map_add,map_smul,map_smul,hz hy (.inr rfl),hz (r.up_layer hy) (.inl rfl),
    smul_zero,smul_zero,zero_add]

end
end PhaseTwo.Manuscript.Long
