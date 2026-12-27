import RealizationCell
import RealizationOppositeCell

/-! # Integrality and common translates for the constructed group -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {r : ℕ} {T : H.Torus r} {η : Lattice r}

namespace Operators
open MatrixHull
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {M : Type} [CharZero L]
  [AddCommGroup M] [Module L M] [Module.Finite L M] (S : Operators d L M)

theorem domain (hp : d.PositiveHeights) : IsDomain (Coord S.group) := by
  let := finiteType S.group
  exact integral_cell (S.dense_cell hp)

theorem geometric (hp : d.PositiveHeights) : S.algebraic.GeometricallyConnected := by
  let := S.domain hp
  exact (separating S.group).geometric

theorem move [IsAlgClosed L] (hp : d.PositiveHeights) (g : S.algebraic.Point L) :
    ∃ p ∈ S.T.half d.twiceRho, ∃ x ∈ S.T.half d.twiceRho,
      p⁻¹*g*x ∈ S.T.half (-d.twiceRho) := by
  let := finiteType S.group
  let := S.domain hp
  exact move_to_opposite (separating S.group) (S.dense_cell hp) g

#print axioms domain
#print axioms geometric
#print axioms move
end Operators
end PhaseTwo.Manuscript.Forms.Construction
