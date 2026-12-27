import PhaseTwo.GroundDescent
import PhaseTwo.GroundHomotopy
import PhaseTwo.ACCriterion

/-!
# Theorem D over arbitrary fields

The absolute criterion is evaluated on the based root data after extension
to an algebraic closure. The resulting isomorphism already exists over the
given field. Over the algebraic closure it gives precisely the integration
bijection, which determines it uniquely. Conversely any contraction, hence
any stable abstract isomorphism, gives a geometric contraction.
-/
namespace PhaseTwo.Ground
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.ChowObstruction

def Absolute (red : G.Reductive) : Prop :=
  TypeACEtaleCover (red.extendField (AlgebraicClosure K))

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]

def GeometricIntegration (red : G.Reductive) (L : Type) [Field L] [Algebra K L] [CharP L 2]
    [IsAlgClosed L] (ψ : G.Involutions ≃ₐ[K] G.Cone) : Prop :=
  RationalIso (G.involutionAction red.smooth) (G.coneAction red.smooth) ψ ∧
  ∀ x : Null (G.extendField L), ∀ a : G.Involutions,
    involutionEval (expPoint (red.extendField L) x).val
      (expPoint (red.extendField L) x).property (G.scalarI L a) =
    coneEval x.val x.property (G.scalarCone L red.smooth (ψ a))

theorem unique_over_field (red : G.Reductive)
    (h : TypeACEtaleCover (red.extendField L)) :
    ∃! ψ, GeometricIntegration red L ψ := by
  obtain ⟨φ,he,hφ⟩ := iso_of_typeACEtaleCover (red.extendField L) h
  obtain ⟨ψ,hr,hψ⟩ := integration_descent (red := red) (φ := φ) hφ he.forward
  have hp (x : Null (G.extendField L)) (a : G.Involutions) :
      involutionEval (expPoint (red.extendField L) x).val
        (expPoint (red.extendField L) x).property (G.scalarI L a) =
      coneEval x.val x.property (G.scalarCone L red.smooth (ψ a)) := by
    rw [hφ,hψ]
    rfl
  refine ⟨ψ,⟨hr,hp⟩,?_⟩
  intro ψ' hψ'
  apply AlgEquiv.ext
  intro a
  let := (Geometric.reductions (R := L) red).1
  apply (G.scalarCone_extends L red.smooth).injective
  exact cone_ext fun x => (hψ'.2 x a).symm.trans (hp x a)

theorem iso_of_absolute (red : G.Reductive) (h : Absolute red) :
    AbstractVarietyIso K G := by
  obtain ⟨ψ,_,_⟩ := unique_over_field (L := AlgebraicClosure K) red h
  exact ⟨ψ⟩

omit [CharP L 2] [IsAlgClosed L] in
theorem geometric_contraction (red : G.Reductive) (h : A1Contractible K G.Involutions) :
    A1Contractible L (G.extendField L).Involutions := by
  let := (Geometric.reductions (R := L) red).2
  exact homotopy_scalar (G.scalarI_extends L) h

omit [CharP L 2] [IsAlgClosed L] in
theorem geometric_contraction_of_stable (red : G.Reductive) (h : StableAbstractVarietyIso K G) :
    A1Contractible L (G.extendField L).Involutions :=
  geometric_contraction red (stableAbstractVarietyIso_implies_a1Contractible G h)

end
end PhaseTwo.Ground
