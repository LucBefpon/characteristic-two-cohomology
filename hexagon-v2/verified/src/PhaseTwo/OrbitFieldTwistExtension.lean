import PhaseTwo.OrbitFieldTwistScalar

/-! # General forms above an arbitrary extension give compatible presentations -/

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


theorem cone_presentation :
    Presentation (G.coneAction red.smooth)
      ((G.extendField E).coneAction (red.extendField E).smooth) (G.scalarCone E red.smooth) I
      u.presentation.action (restriction E (I.map (G.scalarCone E red.smooth))) := by
  let := (Geometric.reductions (R := E) red).1
  exact ⟨G.scalarCone_extends E red.smooth,
    fun _ _ _ _ _ => G.scalarCone_point E red.smooth,Ideal.Quotient.mkₐ_surjective _ _,
    u.presentation.equivariant,Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem.symm⟩

theorem group_presentation :
    Presentation (G.involutionAction red.smooth)
      ((G.extendField E).involutionAction (red.extendField E).smooth) (G.scalarI E) J
      v.presentation.action (restriction E (J.map (G.scalarI E))) := by
  let := (Geometric.reductions (R := E) red).2
  exact ⟨G.scalarI_extends E,G.scalarI_point E red.smooth,Ideal.Quotient.mkₐ_surjective _ _,
    v.presentation.equivariant,Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem.symm⟩

theorem ConeForm.above :
    FieldTest.Compatible (cone_presentation (red := red) u).scalar_quotient
      c.presentation.action u.presentation.action := by
  rw [equal_of_coaction ((cone_presentation (red := red) u).action_unique _ c.presentation.equivariant)]
  exact (cone_presentation (red := red) u).point

theorem GroupForm.above :
    FieldTest.Compatible (group_presentation (red := red) v).scalar_quotient
      g.presentation.action v.presentation.action := by
  rw [equal_of_coaction ((group_presentation (red := red) v).action_unique _ g.presentation.equivariant)]
  exact (group_presentation (red := red) v).point

end
end PhaseTwo.OrbitField
