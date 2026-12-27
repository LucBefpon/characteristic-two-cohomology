import PhaseTwo.OrbitFieldMarkedPairLabels

/-! The inverse direction of the comparison of geometric pairs over a field tower. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)
open SquarePair Orbit

theorem under (E : Type) [Field E] [Algebra K E] [CharP E 2]
    [Algebra E L] [IsScalarTower K E L] (y : Null ((G.extendField E).extendField L)) :
    ∃ x : Null (G.extendField L), Over E red x y := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨hc',hi'⟩ := Geometric.reductions (R := E) red
  obtain ⟨hc'',hi''⟩ := Geometric.reductions (R := L) (red.extendField E)
  let p := (G.scalarCone_extends E red.smooth).point
    (((G.extendField E).scalarCone_extends L (red.extendField E).smooth).point (atNull y))
  let q := (G.scalarI_extends E).point
    (((G.extendField E).scalarI_extends L).point
      (atE ((red.extendField E).extendField L) y))
  let p' := FieldTest.lift (G.scalarCone_extends L red.smooth) p
  let q' := FieldTest.lift (G.scalarI_extends L) q
  have he : Paired (red.extendField L) p' q' :=
    (paired_lift red L p q).mpr
      ((paired_base red E _ _).mp (paired_geometric (red.extendField E) L y))
  obtain ⟨x,hx⟩ := (nullPoints (G.extendField L)).surjective p'
  change atNull x = p' at hx
  rw [← hx] at he
  have hz : atE (red.extendField L) x = q' := (exponential _ x).right he
  refine ⟨x,fun a => ?_,fun b => ?_⟩
  · rw [hx]
    exact FieldTest.lift_apply _ p _
  rw [hz]
  exact FieldTest.lift_apply _ q _

end
end PhaseTwo.OrbitFieldMarkedPair
