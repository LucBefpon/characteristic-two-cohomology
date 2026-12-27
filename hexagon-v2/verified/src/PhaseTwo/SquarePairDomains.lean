import PhaseTwo.RepDMaps
import CharTwo.GeoBase

/-! # Geometric integrality of the two reductions over arbitrary fields -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

include red

theorem domains : IsDomain G.Cone ∧ IsDomain G.Involutions := by
  let L := AlgebraicClosure K
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨dc,di⟩ := Rep.paired_domains (red.extendField L)
  exact ⟨Function.Injective.isDomain _ (G.scalarCone_extends L red.smooth).injective,
    Function.Injective.isDomain _ (G.scalarI_extends L).injective⟩

theorem tensor_domains (L : Type) [Field L] [Algebra K L] :
    IsDomain (L ⊗[K] G.Cone) ∧ IsDomain (L ⊗[K] G.Involutions) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨dc,di⟩ := domains (red.extendField L)
  exact ⟨Function.Injective.isDomain _ (G.scalarCone_extends L red.smooth).equiv.injective,
    Function.Injective.isDomain _ (G.scalarI_extends L).equiv.injective⟩

end
end PhaseTwo.SquarePair
