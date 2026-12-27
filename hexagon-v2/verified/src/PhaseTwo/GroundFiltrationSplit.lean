import PhaseTwo.GroundFiltrationRows

/-! # Descent of every finite pure layer with a geometric good filtration -/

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


open Module UpperField
namespace Form

variable [Algebra.FiniteType K A] (p : Form V Z) (hs : Matches F σ)
include p hs

theorem split (red : G.Reductive) {m : ℤ} (h : PureLayer d Z m) :
    Nonempty (Split d V m (HeightKernel.multiplicity d Z ⊤)) := by
  let := h.finite
  let := p.finite_rank.1
  let c := HeightKernel.multiplicity d Z ⊤
  let r := red.extendField L
  obtain ⟨I,hi,hd,hr⟩ := h.labels r
  have hc (μ : F.P) (hμ : μ ∈ I) : d.W Z (d.height μ) = ⊤ := by
    rw [(hd μ hμ).2.1,h.upper]
  let o := d.orderSectionData r
  let u (j : Index I c) := numbered (project σ V j.1.val).range j.2.val
  let f : M →ₗ[K] Block d I c := LinearMap.pi fun j =>
    (entry σ V j.1.val (u j)).codRestrict _ (p.entry_mem hs (hc _ j.1.property)
      (o.parameters.contracts o.positive) (u j))
  have hin : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact p.detect hs h hi (fun j => congrArg Subtype.val (congrFun hx j))
  have hf (μ : F.P) (hμ : μ ∈ I) : Module.Finite K (GroundSection.induced d μ) ∧
      finrank K (GroundSection.induced d μ) ≤ finrank L (d.nabla μ) := by
    let := (hd μ hμ).2.2
    exact induced_size red.smooth d μ
  have hb := block_size d I c (fun μ hμ => (hf μ hμ).1)
  let := hb.1
  have he : finrank K M = finrank K (Block d I c) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hin) ?_
    rw [hb.2,p.finite_rank.2,hr]
    refine Finset.sum_le_sum fun μ hμ => ?_
    have ha : c μ = finrank L (d.weight Z μ) := by
      rw [show c μ = finrank L (HeightKernel.topWeight d Z ⊤ μ) from rfl,h.top μ (hd μ hμ).2.1]
    rw [ha]
    exact Nat.mul_le_mul_left _ (hf μ hμ).2
  have ho := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hin
  refine ⟨⟨I,hi,fun μ hμ => (hd μ hμ).1,fun μ hμ => (hd μ hμ).2.1,
    fun μ hμ => (hf μ hμ).1,LinearEquiv.ofBijective f ⟨hin,ho⟩,fun j => ?_⟩⟩
  exact entry_test σ V j.1.val (u j)

end Form

end
end PhaseTwo.GroundFiltration
