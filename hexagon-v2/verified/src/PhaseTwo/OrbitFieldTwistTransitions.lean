import PhaseTwo.OrbitFieldTwistToForm

/-! # Twisted and ordinary coactions for arbitrary field transitions -/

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
open Presentation
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
    {y : Null ((G.extendField E).extendField D)}
    (u : ConeForm (red.extendField E) (I.map (G.scalarCone E red.smooth)) y)
    (v : GroupForm (red.extendField E) (J.map (G.scalarI E)) y)
    (t : Forms (red.extendField E) (I.map (G.scalarCone E red.smooth))
      (J.map (G.scalarI E)) y)


theorem ConeForm.toForm_twist (a : c.ring) :
    u.twist.ρ (c.toForm u a) =
      FrobeniusAction.change (G := G) red.smooth (c.toForm_extends u) (c.twist.ρ a) :=
  quotient_change red.smooth (G.scalarExt_extends E) (c.toForm_extends u)
    c.onto c.twist_ext u.twist_ext (c.toForm_ext u) (derived_change E red.smooth) a

theorem GroupForm.toForm_twist (a : g.ring) :
    v.twist.ρ (g.toForm v a) =
      FrobeniusAction.change (G := G) red.smooth (g.toForm_extends v) (g.twist.ρ a) :=
  quotient_change red.smooth (G.scalarT_extends E) (g.toForm_extends v)
    g.tate_onto g.twist_tate v.twist_tate (g.toForm_tate v) (tate_change E red.smooth) a

theorem ConeForm.toForm_representation (a : c.ring) :
    u.representation.ρ (c.toForm u a) =
      (c.toForm_extends u).coactionMap A (c.representation.ρ a) :=
  (change_iff red.smooth (c.toForm_extends u) c.factor u.factor).mp (c.toForm_twist u) a

theorem GroupForm.toForm_representation (a : g.ring) :
    v.representation.ρ (g.toForm v a) =
      (g.toForm_extends v).coactionMap A (g.representation.ρ a) :=
  (change_iff red.smooth (g.toForm_extends v) g.factor v.factor).mp (g.toForm_twist v) a

variable {R : Type} [CommRing R] [Algebra E R] [Algebra K R] [IsScalarTower K E R]

theorem ConeForm.toForm_point (p : u.ring →ₐ[E] R) (z : (G.extendField E).frobeniusTwist.Point R) :
    (c.toForm_extends u).point (u.twist.point p z) = c.twist.point ((c.toForm_extends u).point p)
      (G.frobeniusTwist.restrictPoint E R ((baseIso (G := G) E red.smooth).hom.point z)) :=
  change_point red.smooth (c.toForm_extends u) (c.toForm_twist u) p z

theorem GroupForm.toForm_point (p : v.ring →ₐ[E] R) (z : (G.extendField E).frobeniusTwist.Point R) :
    (g.toForm_extends v).point (v.twist.point p z) = g.twist.point ((g.toForm_extends v).point p)
      (G.frobeniusTwist.restrictPoint E R ((baseIso (G := G) E red.smooth).hom.point z)) :=
  change_point red.smooth (g.toForm_extends v) (g.toForm_twist v) p z

end
end PhaseTwo.OrbitField
