import PhaseTwo.OrbitFieldRegular
import PhaseTwo.SquarePairBase

/-!
# Forms of paired orbit closures

The geometric point x is a witness that an ideal becomes an orbit ideal.
The equalities here are scheme theoretic, also for inseparable base change.
-/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}

def ConeForm (red : G.Reductive) (I : Ideal G.Cone) (x : Null (G.extendField L)) : Prop :=
  I.map (G.scalarCone L red.smooth) = coneIdeal x

def GroupForm (red : G.Reductive) (J : Ideal G.Involutions) (x : Null (G.extendField L)) : Prop :=
  J.map (G.scalarI L) = groupIdeal (red.extendField L) x

structure Forms (red : G.Reductive) (I : Ideal G.Cone) (J : Ideal G.Involutions)
    (x : Null (G.extendField L)) : Prop where
  cone : ConeForm red I x
  group : GroupForm red J x

omit [CharP K 2] in
theorem cone_eq (s : G.Smooth) (x : Null (G.extendField L)) :
    coneIdeal x = ideal ((G.extendField L).coneAction (s.extendField L))
      (coneEval x.val x.property) := by
  rw [← map_kernel (cone_model (s.extendField L) x.property)]
  ext b
  exact (quotient_zero x.property b).symm

theorem ConeForm.presentation (c : ConeForm red I x) :
    Presentation (G.coneAction red.smooth)
      ((G.extendField L).coneAction (red.extendField L).smooth) (G.scalarCone L red.smooth) I
      (lieAct (red.extendField L) x) (quotient x.property) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  exact from_model (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth)
    (cone_model (red.extendField L).smooth x.property) (c.trans (cone_eq red.smooth x))

theorem GroupForm.presentation (c : GroupForm red J x) :
    Presentation (G.involutionAction red.smooth)
      ((G.extendField L).involutionAction (red.extendField L).smooth) (G.scalarI L) J
      (groupAction (red.extendField L) x) (groupRes (red.extendField L) x) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  exact from_model (G.scalarI_extends L) (G.scalarI_point L red.smooth)
    (group_model (red.extendField L) x) c

theorem ConeForm.prime (c : ConeForm red I x) : I.IsPrime := by
  have := coord_domain (red.extendField L) x
  exact (Ideal.Quotient.isDomain_iff_prime _).mp
    (Function.Injective.isDomain _ c.presentation.scalar_quotient.injective)

theorem GroupForm.prime (c : GroupForm red J x) : J.IsPrime := by
  have := group_domain (red.extendField L) x
  exact (Ideal.Quotient.isDomain_iff_prime _).mp
    (Function.Injective.isDomain _ c.presentation.scalar_quotient.injective)

end
end PhaseTwo.OrbitField
