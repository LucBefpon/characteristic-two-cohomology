import PhaseTwo.OrbitFieldTwistExtension

/-! # The canonical base maps on forms of the invariant rings -/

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


abbrev ConeForm.toForm : c.ring →+* u.ring :=
  BarFunctor.firstMap (cone_presentation (red := red) u).scalar_quotient
    c.presentation.action u.presentation.action (c.above u)

abbrev GroupForm.toForm : g.ring →+* v.ring :=
  BarFunctor.firstMap (group_presentation (red := red) v).scalar_quotient
    g.presentation.action v.presentation.action (g.above v)

theorem ConeForm.toForm_val (b : c.ring) :
    (c.toForm u b).val = (cone_presentation (red := red) u).base b.val := rfl

theorem GroupForm.toForm_val (b : g.ring) :
    (g.toForm v b).val = (group_presentation (red := red) v).base b.val := rfl

theorem ConeForm.toForm_extends : Scalar.Extends K E (c.toForm u) :=
  BarFunctor.first_extends _ _ _ (c.above u)

theorem GroupForm.toForm_extends : Scalar.Extends K E (g.toForm v) :=
  BarFunctor.first_extends _ _ _ (g.above v)

theorem ConeForm.toForm_ext (a : G.FirstExt) :
    c.toForm u (c.fromExt a) = u.fromExt (G.scalarExt E a) := by
  apply Subtype.ext
  rw [toForm_val,fromExt_val,base_res,SquarePair.cone_field,fromExt_val]

theorem GroupForm.toForm_tate (a : G.T) :
    g.toForm v (g.fromTate a) = v.fromTate (G.scalarT E a) := by
  apply Subtype.ext
  rw [toForm_val,fromTate_val,base_res,G.scalarI_eval,fromTate_val]

theorem GroupForm.toForm_ext (a : G.FirstExt) :
    g.toForm v (g.fromExt a) = v.fromExt (G.scalarExt E a) := by
  apply Subtype.ext
  rw [toForm_val,fromExt_val,base_res,SquarePair.group_field,fromExt_val]

theorem Forms.toForm_equiv (a : f.cone.ring) :
    f.group.toForm t.group (f.equiv a) = t.equiv (f.cone.toForm t.cone a) := by
  obtain ⟨b,rfl⟩ := f.cone.onto a
  rw [f.equiv_apply,GroupForm.toForm_ext,ConeForm.toForm_ext,t.equiv_apply]

end
end PhaseTwo.OrbitField
