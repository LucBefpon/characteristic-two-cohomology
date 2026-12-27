import PhaseTwo.GroundFiltrationBlock
import PhaseTwo.GroundFiltrationProjected
import PhaseTwo.GroundFiltrationCoordinates

/-! # A separating family of ground-field matrix entries -/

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


open Module Representation UpperField

def numbered (P : Submodule K M) [Module.Finite K P] (n : ℕ) : M →ₗ[K] K :=
  if h : n < finrank K P then coordinate P ⟨n,h⟩ else 0

namespace Form

variable (p : Form V Z) (hs : Matches F σ)
include hs

include p in
theorem detect [Module.Finite K M] {m : ℤ} (h : PureLayer d Z m) {I : Finset F.P}
    (hi : ∀ μ, μ ∈ I ↔ 0 < HeightKernel.multiplicity d Z ⊤ μ)
    {x : M} (hz : ∀ j : Index I (HeightKernel.multiplicity d Z ⊤),
      entry σ V j.1.val (numbered (project σ V j.1.val).range j.2.val) x = 0) : x = 0 := by
  let := h.finite
  let y := p.e.symm ((1:L) ⊗ₜ[K] x)
  suffices he : y = 0 by
    have ht : (1:L) ⊗ₜ[K] x = 0 := by
      rw [← p.e.apply_symm_apply ((1:L) ⊗ₜ[K] x)]
      change p.e y = 0
      rw [he,map_zero]
    obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
    have ha := congrArg (CharTwo.slice u) ht
    rwa [slice_tmul,hu,one_smul,map_zero] at ha
  apply h.detect hi
  intro μ hμ g
  have hl := h.label μ ((hi μ).mp hμ)
  have hr : finrank K (project σ V μ).range ≤ HeightKernel.multiplicity d Z ⊤ μ := by
    rw [HeightKernel.multiplicity,h.top μ hl]
    exact (p.image_size hs d μ).2
  have hh (i : Fin (finrank K (project σ V μ).range)) :
      V.inverseCoeff ((coordinate (project σ V μ).range i).comp (project σ V μ)) x = 0 := by
    have hv := hz ⟨⟨μ,hμ⟩,⟨i.val,lt_of_lt_of_le i.isLt hr⟩⟩
    change entry σ V μ (numbered (project σ V μ).range i.val) x = 0 at hv
    rw [numbered,dite_eq_left i.isLt] at hv
    exact hv
  apply p.e.injective
  apply scalar_ext
  intro u
  have he : entry σ V μ u x = 0 := inverse_zero V u (project σ V μ) hh
  have ha := p.entry_value hs d μ u x g⁻¹
  rw [he,map_zero,Pi.zero_apply,inv_inv] at ha
  rw [map_zero,map_zero]
  exact ha.symm

end Form

end
end PhaseTwo.GroundFiltration
