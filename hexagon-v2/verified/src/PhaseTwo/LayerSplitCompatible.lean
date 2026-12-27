import PhaseTwo.GroundSequenceTest
import PhaseTwo.LayerSplitSupport

/-! # Restriction of a split sequence to three compatible subspaces -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M N D : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {H : AffineGroup K A} {V : H.Representation M} {W : H.Representation N}
    {Z : H.Representation D} {i : M →ₗ[K] N} {f : N →ₗ[K] D}
    {P : Submodule K M} {Q : Submodule K N} {R : Submodule K D}
    {e : SplitExact V W Z i f}

/-- Stability under the group and all four arrows of the splitting. -/
structure Compatible (e : SplitExact V W Z i f) (P : Submodule K M)
    (Q : Submodule K N) (R : Submodule K D) : Prop where
  left : V.CoeffStable P
  middle : W.CoeffStable Q
  right : Z.CoeffStable R
  inclusion : P.map i ≤ Q
  projection : Q.map f ≤ R
  retraction : Q.map e.retract ≤ P
  section_map : R.map e.lift ≤ Q

namespace Compatible
variable (h : Compatible e P Q R)
include h

theorem left_preimage : Q.comap i = P := by
  refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.mp h.inclusion)
  exact h.retraction ⟨i x,hx,LinearMap.congr_fun e.left x⟩

theorem left_image : Q.map e.retract = P := by
  refine le_antisymm h.retraction (fun x hx => ?_)
  exact ⟨i x,h.inclusion ⟨_,hx,rfl⟩,LinearMap.congr_fun e.left x⟩

theorem right_image : Q.map f = R := by
  refine le_antisymm h.projection (fun x hx => ?_)
  exact ⟨e.lift x,h.section_map ⟨_,hx,rfl⟩,LinearMap.congr_fun e.right x⟩

theorem right_preimage : Q.comap e.lift = R := by
  refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.mp h.section_map)
  exact h.projection ⟨e.lift x,hx,LinearMap.congr_fun e.right x⟩

theorem left_inside : P.map i = Q ⊓ LinearMap.ker f := by
  refine le_antisymm (le_inf h.inclusion ?_) ?_
  · rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_ker.mpr ((e.exact _).mpr ⟨x,rfl⟩)
  rintro y ⟨hy,hz⟩
  obtain ⟨x,rfl⟩ := (e.exact y).mp (LinearMap.mem_ker.mp hz)
  exact ⟨x,h.left_preimage ▸ (show x ∈ Q.comap i from hy),rfl⟩

end Compatible
end
end PhaseTwo.LayerSplit
