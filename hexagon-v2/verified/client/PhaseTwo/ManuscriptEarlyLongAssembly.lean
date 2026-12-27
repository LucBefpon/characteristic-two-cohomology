import PhaseTwo.ManuscriptEarlyLongSection
import PhaseTwo.ManuscriptEarlyLongEndcode
import PhaseTwo.ManuscriptEarlyLongMixed

/-! # The rational slice blocks for a Weyl involution -/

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

def Frame.lower (i : r.I) : r.W →ₗ[K] G.lie :=
  (r.lowering i).comp r.v +
    (LinearMap.toSpanSingleton K G.lie (r.low i)).comp ((LinearMap.proj i).comp r.a)

def Frame.block (i : r.I) : Block G r.W where
  F := r.low i
  E := r.high i
  lower := r.lower i
  upper := (r.shiftUp i).comp (r.lower i)
  b := (LinearMap.proj i).comp r.b
  γ := (LinearMap.proj i).comp r.γ

theorem Frame.lower_eq (i : r.I) (w : r.W) :
    r.lower i w = r.lowering i (r.v w) + r.a w i • r.low i := rfl

theorem Frame.lower_mem (i : r.I) (w : r.W) : r.lower i w ∈ r.layer i (-2) := by
  rw [r.lower_eq]
  exact Submodule.add_mem _ (r.lower_layer i (r.lowering_mem i _))
    (Submodule.smul_mem _ _ (r.low_layer i))

theorem Frame.L_mem (i : r.I) (w : r.W) : (r.block i).L w ∈ r.layer i (-2) :=
  Submodule.add_mem _ (r.low_layer i) (r.lower_mem i w)

theorem Frame.H_eq (i : r.I) : (r.block i).H = r.axis i := r.axis_eq i

theorem Frame.U_eq (i : r.I) (w : r.W) :
    (r.block i).U w = r.shiftUp i ((r.block i).L w) := by
  change r.high i + r.shiftUp i (r.lower i w) = r.shiftUp i (r.low i + r.lower i w)
  rw [map_add,r.up_low]

theorem Frame.lower_cycle (i : r.I) (w : r.W) :
    r.lower i (r.product.rsq w) = G.model.ad (r.m w) ((r.block i).L w) := by
  change _ = G.model.ad (r.m w) (r.low i + r.lower i w)
  rw [r.lower_eq,r.lower_eq,r.a_sq,Pi.zero_apply,zero_smul,add_zero,r.shift_cycle,
    map_add,map_add,map_smul,r.V_low (r.m_mem w),smul_zero,add_zero,zero_add]

theorem Frame.upper_cycle (i : r.I) (w : r.W) :
    (r.block i).upper (r.product.rsq w) = G.model.ad (r.m w) ((r.block i).U w) := by
  change r.shiftUp i (r.lower i _) = _
  rw [r.lower_cycle,r.up_equivariant (r.m_mem w),r.U_eq]

theorem Frame.block_mixed (i : r.I) (w : r.W) :
    G.model.ad ((r.block i).L w) ((r.block i).U w) ∈ K ∙ (r.block i).H := by
  have he : (r.block i).L w = r.lowering i (r.v w) + (1 + r.a w i) • r.low i := by
    change r.low i + r.lower i w = _
    rw [r.lower_eq,add_smul,one_smul]
    abel
  rw [r.H_eq,r.U_eq,he]
  exact r.mixed (r.lowering_mem i _) _

end
end PhaseTwo.Manuscript.Long
