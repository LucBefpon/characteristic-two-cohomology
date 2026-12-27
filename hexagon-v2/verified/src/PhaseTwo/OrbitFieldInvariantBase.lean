import PhaseTwo.OrbitFieldSplitting
import PhaseTwo.COrderRestriction

/-! # Scalar comparison on the two infinitesimal invariant quotients -/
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
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)

abbrev ConeForm.scalar : c.ring →+* lieRing (red.extendField L) x :=
  BarFunctor.firstMap c.presentation.scalar_quotient c.presentation.action _ c.presentation.point

abbrev GroupForm.scalar : g.ring →+* groupRing (red.extendField L) x :=
  BarFunctor.firstMap g.presentation.scalar_quotient g.presentation.action _ g.presentation.point

theorem ConeForm.scalar_extends : Scalar.Extends K L c.scalar := c.presentation.invariant_extends

theorem GroupForm.scalar_extends : Scalar.Extends K L g.scalar := g.presentation.invariant_extends

theorem ConeForm.scalar_val (a : c.ring) : (c.scalar a).val = c.presentation.base a.val := rfl

theorem GroupForm.scalar_val (a : g.ring) : (g.scalar a).val = g.presentation.base a.val := rfl

theorem ConeForm.scalar_ext (a : G.FirstExt) :
    c.scalar (c.fromExt a) = Orbit.fromExt (red.extendField L) x (G.scalarExt L a) := by
  apply Subtype.ext
  rw [scalar_val,fromExt_val,Presentation.base_res,cone_field,Orbit.fromExt_val]
  rfl

theorem GroupForm.scalar_tate (t : G.T) :
    g.scalar (g.fromTate t) = Orbit.fromTate (red.extendField L) x (G.scalarT L t) := by
  apply Subtype.ext
  rw [scalar_val,fromTate_val,Presentation.base_res,G.scalarI_eval]
  rfl

theorem GroupForm.scalar_ext (a : G.FirstExt) :
    g.scalar (g.fromExt a) =
      Orbit.fromTate (red.extendField L) x (splitting (red.extendField L) (G.scalarExt L a)) := by
  rw [fromExt,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,g.scalar_tate,splitting_scalar]

theorem Forms.scalar_equiv {e : lieRing (red.extendField L) x ≃ₐ[L] groupRing (red.extendField L) x}
    (he : RestrictedSplitting (red.extendField L) x e) (a : f.cone.ring) :
    f.group.scalar (f.equiv a) = e (f.cone.scalar a) := by
  obtain ⟨v,rfl⟩ := f.cone.onto a
  rw [f.equiv_apply,ConeForm.scalar_ext,GroupForm.scalar_ext,he.ext_square]

end
end PhaseTwo.OrbitField
