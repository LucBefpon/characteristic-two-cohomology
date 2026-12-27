import PhaseTwo.OrbitFieldChainIntegral
import PhaseTwo.RepCentralizer

/-! # Smooth, geometrically integral canonical subgroups at every rational mark -/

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


theorem cone_prime [IsAlgClosed K] (p : G.Cone →ₐ[K] K) :
    ((G.coneAction red.smooth).schemeStabilizer p).ideal.radical.IsPrime := by
  obtain ⟨x,rfl⟩ := (nullPoints G).surjective p
  exact Rep.cone_stabilizer_prime red x.property

theorem group_prime [IsAlgClosed K] (p : G.Involutions →ₐ[K] K) :
    ((G.involutionAction red.smooth).schemeStabilizer p).ideal.radical.IsPrime := by
  obtain ⟨x,rfl⟩ := G.involutionPoints.symm.surjective p
  exact Rep.involution_stabilizer_prime red x.property

theorem cone_integral (p : G.Cone →ₐ[K] K) : IntegralImage (G.coneAction red.smooth) p := by
  intro L _ _ _
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := (CharTwo.Geometric.reductions (R := L) red).1
  let w := G.scalarCone_extends L red.smooth
  apply geometric_domain w (fun _ _ _ _ _ => G.scalarCone_point L red.smooth)
    (FieldTest.lift_apply w ((Algebra.ofId K L).comp p)) red.smooth
    (cone_height (red.extendField L) _)
  exact cone_prime (red.extendField L) _

theorem cone_image (p : G.Cone →ₐ[K] K) :
    let T := twistSubgroup (G.coneAction red.smooth) p
    T.scheme.Smooth ∧ T.scheme.GeometricallyConnected ∧
      ∀ (E : Type) [Field E] [Algebra K E], IsDomain (E ⊗[K] T.Coord) :=
  ⟨(cone_integral red p).smooth,(cone_integral red p).connected,(cone_integral red p).domain⟩

theorem group_integral (p : G.Involutions →ₐ[K] K) : IntegralImage (G.involutionAction red.smooth) p := by
  intro L _ _ _
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := (CharTwo.Geometric.reductions (R := L) red).2
  let w := G.scalarI_extends L
  apply geometric_domain w (G.scalarI_point L red.smooth)
    (FieldTest.lift_apply w ((Algebra.ofId K L).comp p)) red.smooth
    (group_height (red.extendField L) _)
  exact group_prime (red.extendField L) _

theorem group_image (p : G.Involutions →ₐ[K] K) :
    let T := twistSubgroup (G.involutionAction red.smooth) p
    T.scheme.Smooth ∧ T.scheme.GeometricallyConnected ∧
      ∀ (E : Type) [Field E] [Algebra K E], IsDomain (E ⊗[K] T.Coord) :=
  ⟨(group_integral red p).smooth,(group_integral red p).connected,(group_integral red p).domain⟩

end
end PhaseTwo.OrbitFieldChain
