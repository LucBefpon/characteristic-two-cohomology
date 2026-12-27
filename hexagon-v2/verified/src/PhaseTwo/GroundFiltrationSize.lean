import PhaseTwo.GroundFiltrationForm
import PhaseTwo.ABDimensionLinear

/-! # Comparing vector space sizes under relative Frobenius -/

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


open Module
omit [CharP K 2] [IsAlgClosed L] in
theorem square_bound [Module.Finite L N] (j : L ⊗[K] M →+ N)
    (hj : Function.Injective j) (hc : ∀ (a : L) x, j (a^2 • x) = a • j x) :
    Module.Finite K M ∧ finrank K M ≤ finrank L N := by
  have h := rank_le_of_injective_injectiveₛ (frobenius L 2) j
    (frobenius_inj L 2) hj hc
  have ht := rank_lt_aleph0 L N
  have hf : Module.Finite L (L ⊗[K] M) := rank_lt_aleph0_iff.mp (lt_of_le_of_lt h ht)
  refine ⟨ABDimension.descend_finite (LinearEquiv.refl L (L ⊗[K] M)),?_⟩
  rw [← Module.finrank_baseChange (R := L)]
  exact Cardinal.toNat_le_toNat h ht

namespace Form
variable (p : Form V Z)

omit [CharP L 2] [IsAlgClosed L] in
theorem smul_symm (a : L) (x : L ⊗[K] M) : p.e.symm (a^2 • x) = a • p.e.symm x := by
  apply p.e.injective
  rw [p.e.apply_symm_apply,p.smul,p.e.apply_symm_apply]

include p in
theorem finite_rank [Module.Finite L N] : Module.Finite K M ∧ finrank K M = finrank L N := by
  have h := square_bound p.e.symm.toAddMonoidHom p.e.symm.injective p.smul_symm
  have he := rank_eq_of_equiv_equiv (frobenius L 2) p.e
    (frobeniusEquiv L 2).bijective p.smul
  refine ⟨h.1,?_⟩
  rw [← Module.finrank_baseChange (R := L),finrank,finrank,he]

end Form

end
end PhaseTwo.GroundFiltration
