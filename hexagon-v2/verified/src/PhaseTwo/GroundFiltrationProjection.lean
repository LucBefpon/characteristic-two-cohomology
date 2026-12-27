import PhaseTwo.GroundFiltrationForm

/-! # A split torus descends the geometric weight projector -/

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


open Representation UpperField AddMonoidAlgebra
namespace Form
variable (p : Form V Z) (hs : Matches F σ)
include hs

theorem weight_project (μ : F.P) {x : N} {ν : F.P} (hx : x ∈ d.weight Z ν) :
    (project σ V μ).baseChange L (p.e x) = p.e ((d.split Z).proj μ x) := by
  apply scalar_ext
  intro u
  rw [project,operator_scalar,p.coefficient hs u hx,scalar_tmul,read_single]
  by_cases h : ν = μ
  · subst ν
    rw [(d.split Z).proj_same hx,ite_eq_left rfl,one_smul]
  rw [(d.split Z).proj_other (Ne.symm h) hx,map_zero,map_zero,ite_eq_right h,zero_smul]

theorem project_eq (d : F.Data) (μ : F.P) (x : N) :
    (project σ V μ).baseChange L (p.e x) = p.e ((d.split Z).proj μ x) := by
  rw [← (d.split Z).sum_proj x,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => p.weight_project hs μ ((d.split Z).weight_proj i x))

theorem project_ground (d : F.Data) (μ : F.P) (x : M) :
    p.e ((d.split Z).proj μ (p.e.symm ((1:L) ⊗ₜ[K] x))) = (1:L) ⊗ₜ[K] project σ V μ x := by
  rw [← p.project_eq hs,p.e.apply_symm_apply,LinearMap.baseChange_tmul]

end Form

end
end PhaseTwo.GroundFiltration
