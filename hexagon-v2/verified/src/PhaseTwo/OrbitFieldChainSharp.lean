import PhaseTwo.OrbitFieldChainCriterion

/-! # Ground-field criteria and the height of the stabilizers -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry LineField
variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)


theorem cone_height (p : G.Cone →ₐ[K] K) :
    HeightOne ((G.coneAction red.smooth).schemeStabilizer p).ideal := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := (CharTwo.Geometric.reductions (R := L) red).1
  let w := G.scalarCone_extends L red.smooth
  exact height_of_observed w (fun _ _ _ _ _ => G.scalarCone_point L red.smooth)
    (FieldTest.lift_apply w ((Algebra.ofId K L).comp p))
    (observed_cone (red.extendField L) _) (full_cone (red.extendField L) _)

theorem cone_criterion (p : G.Cone →ₐ[K] K) :
    invariant (G.coneAction red.smooth) p =
      relative (redRight (G.coneAction red.smooth) p) ↔
    Geometric (G.coneAction red.smooth) p := by
  refine ⟨fun he => ?_,(cone red p).relative_eq⟩
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := (CharTwo.Geometric.reductions (R := L) red).1
  let w := G.scalarCone_extends L red.smooth
  exact reduction_reduced w (fun _ _ _ _ _ => G.scalarCone_point L red.smooth)
    (FieldTest.lift_apply w ((Algebra.ofId K L).comp p)) red.smooth
    (observed_cone (red.extendField L) _) (full_cone (red.extendField L) _) he.le

theorem group_height (p : G.Involutions →ₐ[K] K) :
    HeightOne ((G.involutionAction red.smooth).schemeStabilizer p).ideal := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := (CharTwo.Geometric.reductions (R := L) red).2
  let w := G.scalarI_extends L
  exact height_of_observed w (G.scalarI_point L red.smooth)
    (FieldTest.lift_apply w ((Algebra.ofId K L).comp p))
    (observed_group (red.extendField L) _) (full_group (red.extendField L) _)

theorem group_criterion (p : G.Involutions →ₐ[K] K) :
    invariant (G.involutionAction red.smooth) p =
      relative (redRight (G.involutionAction red.smooth) p) ↔
    Geometric (G.involutionAction red.smooth) p := by
  refine ⟨fun he => ?_,(group red p).relative_eq⟩
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := (CharTwo.Geometric.reductions (R := L) red).2
  let w := G.scalarI_extends L
  exact reduction_reduced w (G.scalarI_point L red.smooth)
    (FieldTest.lift_apply w ((Algebra.ofId K L).comp p)) red.smooth
    (observed_group (red.extendField L) _) (full_group (red.extendField L) _) he.le

end
end PhaseTwo.OrbitFieldChain
