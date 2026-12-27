import PhaseTwo.OrbitFieldChainStable
import PhaseTwo.OrbitOrder
import PhaseTwo.ConeScaleBase

/-! # Theorem C's orbit-image display for all ground rational marks -/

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


theorem full_cone [IsAlgClosed K] (p : G.Cone →ₐ[K] K) :
    Full (G.coneAction red.smooth) p := by
  obtain ⟨x,rfl⟩ := (nullPoints G).surjective p
  exact cone_full red x

theorem full_group [IsAlgClosed K] (p : G.Involutions →ₐ[K] K) :
    Full (G.involutionAction red.smooth) p := by
  obtain ⟨x,hx⟩ := (expEquiv red).surjective (G.involutionPoints p)
  have he : atE red x = p := by
    change G.involutionPoints.symm (expEquiv red x) = _
    rw [hx,Equiv.symm_apply_apply]
  rw [← he]
  exact group_full red x (cone_full red x)

/-- All square-zero orbit closures. In particular the three
intersections in Display are unconditional. -/
theorem cone (p : G.Cone →ₐ[K] K) : Display (G.coneAction red.smooth) p := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := (CharTwo.Geometric.reductions (R := L) red).1
  let w := G.scalarCone_extends L red.smooth
  exact display w (fun _ _ _ _ _ => G.scalarCone_point L red.smooth)
    (FieldTest.lift_apply w ((Algebra.ofId K L).comp p)) red.smooth (full_cone (red.extendField L) _)

/-- All involution orbit closures, without any assumption on the field of
definition of a paired square-zero representative. -/
theorem group (p : G.Involutions →ₐ[K] K) : Display (G.involutionAction red.smooth) p := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := (CharTwo.Geometric.reductions (R := L) red).2
  let w := G.scalarI_extends L
  exact display w (G.scalarI_point L red.smooth)
    (FieldTest.lift_apply w ((Algebra.ofId K L).comp p)) red.smooth (full_group (red.extendField L) _)

variable (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]

theorem cone_geometric {p : G.Cone →ₐ[K] K} {q : (G.extendField L).Cone →ₐ[L] L}
    (hp : ∀ b, q (G.scalarCone L red.smooth b) = algebraMap K L (p b)) (a : A) :
    a ∈ invariant (G.coneAction red.smooth) p ↔ (1:L) ⊗ₜ[K] a ∈
      squareSet (((G.extendField L).coneAction (red.extendField L).smooth).reducedRight q) := by
  let := (CharTwo.Geometric.reductions (R := L) red).1
  exact geometric_square (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) hp red.smooth
    (full_cone (red.extendField L) _) a

theorem group_geometric {p : G.Involutions →ₐ[K] K} {q : (G.extendField L).Involutions →ₐ[L] L}
    (hp : ∀ b, q (G.scalarI L b) = algebraMap K L (p b)) (a : A) :
    a ∈ invariant (G.involutionAction red.smooth) p ↔ (1:L) ⊗ₜ[K] a ∈
      squareSet (((G.extendField L).involutionAction (red.extendField L).smooth).reducedRight q) := by
  let := (CharTwo.Geometric.reductions (R := L) red).2
  exact geometric_square (G.scalarI_extends L) (G.scalarI_point L red.smooth) hp red.smooth
    (full_group (red.extendField L) _) a

end
end PhaseTwo.OrbitFieldChain
