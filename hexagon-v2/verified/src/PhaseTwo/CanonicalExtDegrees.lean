import PhaseTwo.CanonicalProjectionChange
import PhaseTwo.AB
import CharTwo.DerivedScalarAction
import CharTwo.SymbolCanonicalInternal

/-!
# Graded base change for the original Ext ring

The cohomological projections extend to the actual projections over
the new field. Extracting a coefficient also preserves each degree,
including the negative degrees where the grading is zero.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]

theorem ext_noetherian (red : G.Reductive) : IsNoetherianRing G.FirstExt := by
  let := G.T_finiteType
  let := Algebra.FiniteType.of_surjective (splitting red).symm.toAlgHom
    (splitting red).symm.surjective
  exact Algebra.FiniteType.isNoetherianRing K _

theorem ext_piece (G : AffineGroup K A) (i : ℕ) (x : G.FirstExt) :
    x ∈ G.FirstExtq i ↔ G.extComponent i x = x := by
  obtain ⟨v,rfl⟩ := G.barExt.surjective x
  rw [G.extComponent_bar,G.barExt_mem_iff,G.barExt.injective.eq_iff]
  exact ⟨Bar.component_same,fun e => e ▸ Bar.component_mem K G.Aug v i⟩

theorem compatible_ext (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] [CharP L 2] :
    Compatible (G.scalarExt_extends L) G.extGrading (G.extendField L).extGrading := by
  apply Compatible.of_base (G.scalarExt_extends L) G.extInternal (G.extendField L).extInternal
  intro j x hx
  change x ∈ G.extDegree j at hx
  change _ ∈ (G.extendField L).extDegree j
  rcases lt_or_ge j 0 with hj|hj
  · rw [G.extDegree_neg hj,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  rw [← Int.toNat_of_nonneg hj,G.extDegree_nat,ext_piece] at hx
  rw [← Int.toNat_of_nonneg hj,(G.extendField L).extDegree_nat,ext_piece,G.scalarExt_component,hx]

end
end PhaseTwo.CanonicalField
