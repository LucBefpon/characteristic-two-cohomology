import PhaseTwo.OrbitFieldSplitMap
import PhaseTwo.SquarePairField
import CharTwo.GeoBase

/-! # Separable extension commutes with both partner-ideal formulas -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (E : Type) [Field E] [Algebra K E] [CharP E 2]

theorem forward_comap_of_independent (h : SquareIndependent K E) (I : Ideal G.Cone) :
    (I.comap (forward red)).map (G.scalarI E) =
      (I.map (G.scalarCone E red.smooth)).comap (forward (red.extendField E)) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := E) red
  exact h.map_comap (G.scalarI_extends E) (G.scalarCone_extends E red.smooth)
    _ _ (fun b => (forward_field red E b).symm) (forward_scalar (red.extendField E)) I

theorem backward_comap_of_independent (h : SquareIndependent K E) (J : Ideal G.Involutions) :
    (J.comap (backward red)).map (G.scalarCone E red.smooth) =
      (J.map (G.scalarI E)).comap (backward (red.extendField E)) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := E) red
  exact h.map_comap (G.scalarCone_extends E red.smooth) (G.scalarI_extends E)
    _ _ (fun a => (backward_field red E a).symm) (backward_scalar (red.extendField E)) J

variable [Algebra.IsSeparable K E]

theorem forward_comap (I : Ideal G.Cone) :
    (I.comap (forward red)).map (G.scalarI E) =
      (I.map (G.scalarCone E red.smooth)).comap (forward (red.extendField E)) :=
  forward_comap_of_independent red E (square_independent K E) I

theorem backward_comap (J : Ideal G.Involutions) :
    (J.comap (backward red)).map (G.scalarCone E red.smooth) =
      (J.map (G.scalarI E)).comap (backward (red.extendField E)) :=
  backward_comap_of_independent red E (square_independent K E) J
end
end PhaseTwo.OrbitFieldSplit
