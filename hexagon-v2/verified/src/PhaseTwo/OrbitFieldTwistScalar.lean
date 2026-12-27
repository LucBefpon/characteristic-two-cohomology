import PhaseTwo.OrbitFieldTwistChange
import PhaseTwo.OrbitFieldTwistGeometric
import PhaseTwo.OrbitFieldInvariantBase

/-! # The canonical twist coactions commute with the geometric presentations -/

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
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)


theorem geometric_rational [IsAlgClosed K] {z : Null G}
    {e : lieRing red z ≃ₐ[K] groupRing red z} (h : RestrictedSplitting red z e) :
    RationalIso (geometricCone red z) (geometricGroup red z) e :=
  rationalIso_of_equivariant ((FrobeniusAction.equivariant_iff red.smooth
    (geometricCone_factor red z) (geometricGroup_factor red z) _).mpr h.equiv)

theorem ConeForm.twist_scalar (a : c.ring) :
    (geometricCone (red.extendField L) x).ρ (c.scalar a) =
      FrobeniusAction.change (G := G) red.smooth c.scalar_extends (c.twist.ρ a) :=
  quotient_change red.smooth (G.scalarExt_extends L) c.scalar_extends c.onto c.twist_ext
    (geometricCone_ext (red.extendField L) x) c.scalar_ext (derived_change L red.smooth) a

theorem GroupForm.twist_scalar (a : g.ring) :
    (geometricGroup (red.extendField L) x).ρ (g.scalar a) =
      FrobeniusAction.change (G := G) red.smooth g.scalar_extends (g.twist.ρ a) :=
  quotient_change red.smooth (G.scalarT_extends L) g.scalar_extends g.tate_onto g.twist_tate
    (geometricGroup_tate (red.extendField L) x) g.scalar_tate (tate_change L red.smooth) a

theorem ConeForm.representation_scalar (a : c.ring) :
    (onLieRing (red.extendField L) x).ρ (c.scalar a) =
      c.scalar_extends.coactionMap A (c.representation.ρ a) :=
  (change_iff red.smooth c.scalar_extends c.factor
    (geometricCone_factor (red.extendField L) x)).mp c.twist_scalar a

theorem GroupForm.representation_scalar (a : g.ring) :
    (onGroupRing (red.extendField L) x).ρ (g.scalar a) =
      g.scalar_extends.coactionMap A (g.representation.ρ a) :=
  (change_iff red.smooth g.scalar_extends g.factor
    (geometricGroup_factor (red.extendField L) x)).mp g.twist_scalar a

end
end PhaseTwo.OrbitField
