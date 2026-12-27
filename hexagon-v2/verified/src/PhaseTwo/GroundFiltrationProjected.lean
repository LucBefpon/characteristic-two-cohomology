import PhaseTwo.GroundFiltrationProjection
import PhaseTwo.GroundFiltrationSize

/-! # Scalar comparison for the image of a weight projector -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}


open UpperField Module
namespace Form

variable (p : Form V Z) (hs : Matches F σ)
include hs

theorem image_member (d : F.Data) (μ : F.P)
    (x : L ⊗[K] LinearMap.range (project σ V μ)) :
    p.e.symm (((LinearMap.range (project σ V μ)).subtype.baseChange L) x) ∈ d.weight Z μ := by
  have ho : Function.Surjective (project σ V μ).rangeRestrict := by
    rintro ⟨_,y,rfl⟩
    exact ⟨y,rfl⟩
  obtain ⟨z,rfl⟩ := LinearMap.baseChange_surjective L ho x
  obtain ⟨y,rfl⟩ := p.e.surjective z
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,LinearMap.subtype_comp_rangeRestrict,
    p.project_eq hs d,p.e.symm_apply_apply]
  exact (d.split Z).weight_proj _ _

include p in
theorem image_size [Module.Finite L N] (d : F.Data) (μ : F.P) :
    Module.Finite K (LinearMap.range (project σ V μ)) ∧
      finrank K (LinearMap.range (project σ V μ)) ≤ finrank L (d.weight Z μ) := by
  let U := LinearMap.range (project σ V μ)
  let j : L ⊗[K] U →+ d.weight Z μ := AddMonoidHom.mk'
    (fun x => ⟨_,p.image_member hs d μ x⟩) (by intro x y; exact Subtype.ext (by
      change p.e.symm (U.subtype.baseChange L (x+y)) = _
      rw [map_add,map_add]; rfl))
  apply square_bound j
  · intro x y he
    exact ABDimension.injective_subtype L U (p.e.symm.injective (congrArg Subtype.val he))
  intro c x
  apply Subtype.ext
  change p.e.symm (U.subtype.baseChange L (c^2 • x)) = _
  rw [map_smul,p.smul_symm]
  rfl

end Form

end
end PhaseTwo.GroundFiltration
