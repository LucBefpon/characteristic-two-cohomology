import PhaseTwo.KernelFieldPair
import PhaseTwo.KernelFieldStabilizer
import PhaseTwo.DLine

/-! # Stabilizers and geometrically dense orbits of the paired varieties -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable (red : G.Reductive) (x : Null G) (y : Invol G)

/-- The orbit morphism is dominant, without any density requirement on rational points. -/
def Dense (red : G.Reductive) (x : Null G) : Prop :=
  Function.Injective ((G.coneAction red.smooth).orbitAt (atNull x))

abbrev LieStab := (G.coneAction red.smooth).schemeStabilizer (atNull x)
abbrev GroupStab :=
  (G.involutionAction red.smooth).schemeStabilizer (involutionEval y.val y.property)

def EqualStabilizers : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R],
    (LieStab red x).points R = (GroupStab red y).points R

omit [CharP L 2] in
theorem equal_iff_ideal :
    EqualStabilizers red x y ↔ (LieStab red x).ideal = (GroupStab red y).ideal := by
  constructor
  · intro h
    exact le_antisymm (DLine.equation_order fun S _ _ => (h S).ge)
      (DLine.equation_order fun S _ _ => (h S).le)
  intro h S _ _
  apply Subgroup.ext
  intro g
  rw [SubgroupEquations.test,SubgroupEquations.test,h]

theorem dense_extend : Dense (red.extendField L) (extendNull red L x) ↔ Dense red x := by
  let := (Geometric.reductions (R := L) red).1
  exact orbit_injective (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (extendNull_apply red L x)

theorem lie_ideal :
    (LieStab red x).ideal.map (Scalar.incl K L A) =
      (LieStab (red.extendField L) (extendNull red L x)).ideal := by
  let := (Geometric.reductions (R := L) red).1
  exact stabilizer_ideal (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (extendNull_apply red L x)

theorem group_ideal :
    (GroupStab red y).ideal.map (Scalar.incl K L A) =
      (GroupStab (red.extendField L) (extendGroup L y)).ideal := by
  let := (Geometric.reductions (R := L) red).2
  exact stabilizer_ideal (G.scalarI_extends L)
    (G.scalarI_point L red.smooth) (extendGroup_apply L y)

theorem lie_iso :
    ∃ e : (LieStab (red.extendField L) (extendNull red L x)).scheme.Isomorphism
        ((LieStab red x).scheme.extendField L),
      ((LieStab red x).incl.scalarExtension L).comp e.hom =
        (LieStab (red.extendField L) (extendNull red L x)).incl := by
  let := (Geometric.reductions (R := L) red).1
  exact stabilizer_iso (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (extendNull_apply red L x)

theorem group_iso :
    ∃ e : (GroupStab (red.extendField L) (extendGroup L y)).scheme.Isomorphism
        ((GroupStab red y).scheme.extendField L),
      ((GroupStab red y).incl.scalarExtension L).comp e.hom =
        (GroupStab (red.extendField L) (extendGroup L y)).incl := by
  let := (Geometric.reductions (R := L) red).2
  exact stabilizer_iso (G.scalarI_extends L) (G.scalarI_point L red.smooth) (extendGroup_apply L y)

theorem equal_extend :
    EqualStabilizers (red.extendField L) (extendNull red L x) (extendGroup L y) ↔
      EqualStabilizers red x y := by
  rw [equal_iff_ideal,equal_iff_ideal,← lie_ideal,← group_ideal]
  refine ⟨fun h => ?_,fun h => congrArg (Ideal.map (Scalar.incl K L A)) h⟩
  apply Ideal.ext
  intro a
  rw [← (Scalar.Extends.original K L A).map_mem_iff,
    ← (Scalar.Extends.original K L A).map_mem_iff (I := (GroupStab red y).ideal),h]

end
end PhaseTwo.KernelField
