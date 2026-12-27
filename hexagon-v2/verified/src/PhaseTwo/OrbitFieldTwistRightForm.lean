import PhaseTwo.OrbitFieldTwistRightScalar

/-! # The scalar isomorphism of translation actions in the two rational charts -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit FrobeniusAction
variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}

    {p : G.Cone →ₐ[K] K} {q : G.Involutions →ₐ[K] K}
    (m : ConeForm red (ideal (G.coneAction red.smooth) p) x)
    (n : GroupForm red (ideal (G.involutionAction red.smooth) q) x)
    (f : Forms red (ideal (G.coneAction red.smooth) p)
      (ideal (G.involutionAction red.smooth) q) x)
open OrbitFieldChain
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
    {y : Null ((G.extendField E).extendField D)}
    {p' : (G.extendField E).Cone →ₐ[E] E} {q' : (G.extendField E).Involutions →ₐ[E] E}
    (hp : ∀ b, p' (G.scalarCone E red.smooth b) = algebraMap K E (p b))
    (hq : ∀ b, q' (G.scalarI E b) = algebraMap K E (q b))
    (m' : ConeForm (red.extendField E)
      (ideal ((G.extendField E).coneAction (red.extendField E).smooth) p') y)
    (n' : GroupForm (red.extendField E)
      (ideal ((G.extendField E).involutionAction (red.extendField E).smooth) q') y)
open SquarePair


def coneRightBase (hp : ∀ b, p' (G.scalarCone E red.smooth b) = algebraMap K E (p b)) : twistRight (G.coneAction red.smooth) p →+*
    twistRight ((G.extendField E).coneAction (red.extendField E).smooth) p' := by
  let := (CharTwo.Geometric.reductions (R := E) red).1
  exact orbitBase (G.scalarCone_extends E red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point E red.smooth) hp red.smooth

def groupRightBase (red : G.Reductive) (hq : ∀ b, q' (G.scalarI E b) = algebraMap K E (q b)) :
    twistRight (G.involutionAction red.smooth) q →+*
    twistRight ((G.extendField E).involutionAction (red.extendField E).smooth) q' := by
  let := (CharTwo.Geometric.reductions (R := E) red).2
  exact orbitBase (G.scalarI_extends E) (G.scalarI_point E red.smooth) hq red.smooth

theorem coneRightBase_extends : Scalar.Extends K E (coneRightBase (red := red) hp) := by
  let := (CharTwo.Geometric.reductions (R := E) red).1
  exact orbitBase_extends (G.scalarCone_extends E red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point E red.smooth) hp red.smooth

theorem groupRightBase_extends : Scalar.Extends K E (groupRightBase red hq) := by
  let := (CharTwo.Geometric.reductions (R := E) red).2
  exact orbitBase_extends (G.scalarI_extends E) (G.scalarI_point E red.smooth) hq red.smooth

theorem ConeForm.right_base (a : G.FirstExt) :
    coneRightBase (red := red) hp (m.rightEquiv (m.fromExt a)) =
      m'.rightEquiv (m'.fromExt (G.scalarExt E a)) := by
  let := (CharTwo.Geometric.reductions (R := E) red).1
  let w := G.scalarCone_extends E red.smooth
  have hw : FieldTest.Compatible w (G.coneAction red.smooth)
      ((G.extendField E).coneAction (red.extendField E).smooth) :=
    fun _ _ _ _ _ => G.scalarCone_point E red.smooth
  apply Subtype.ext
  apply (G.extendField E).relativeFrobenius_injective (red.extendField E).smooth
  refine (orbitBase_pull w hw hp red.smooth (m.rightEquiv (m.fromExt a))).trans ?_
  rw [m.right_pull,m'.right_pull]
  change (1 : E) ⊗ₜ[K] OrbitFieldChain.pull (G.coneAction red.smooth) p (res _ _ (onCone red a)) =
    OrbitFieldChain.pull ((G.extendField E).coneAction (red.extendField E).smooth) p' (res _ _ (onCone (red.extendField E) (G.scalarExt E a)))
  rw [pull_res,pull_res,← cone_field,KernelField.orbit_apply w hw hp]

theorem GroupForm.right_base (a : G.T) :
    groupRightBase red hq (n.rightEquiv (n.fromTate a)) =
      n'.rightEquiv (n'.fromTate (G.scalarT E a)) := by
  let := (CharTwo.Geometric.reductions (R := E) red).2
  let w := G.scalarI_extends E
  have hw : FieldTest.Compatible w (G.involutionAction red.smooth)
      ((G.extendField E).involutionAction (red.extendField E).smooth) :=
    G.scalarI_point E red.smooth
  apply Subtype.ext
  apply (G.extendField E).relativeFrobenius_injective (red.extendField E).smooth
  refine (orbitBase_pull w hw hq red.smooth (n.rightEquiv (n.fromTate a))).trans ?_
  rw [n.right_pull,n'.right_pull]
  change (1 : E) ⊗ₜ[K] OrbitFieldChain.pull (G.involutionAction red.smooth) q (res _ _ (G.evalT a)) =
    OrbitFieldChain.pull ((G.extendField E).involutionAction (red.extendField E).smooth) q' (res _ _ ((G.extendField E).evalT (G.scalarT E a)))
  rw [pull_res,pull_res,← G.scalarI_eval,KernelField.orbit_apply w hw hq]

end
end PhaseTwo.OrbitField
