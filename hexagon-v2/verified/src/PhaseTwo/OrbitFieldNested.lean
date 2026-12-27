import PhaseTwo.OrbitFieldHomogeneous
import PhaseTwo.OrbitFieldSymbolAction

/-! # Restrictions between ground forms with independent geometric witnesses -/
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
variable {E : Type} [Field E] [Algebra K E] [CharP E 2] [IsAlgClosed E]
    {y : Null (G.extendField E)} {U : Ideal G.Cone} {V : Ideal G.Involutions}
    (f : Forms red I J x) (k : Forms red U V y) (h : I ≤ U)
namespace Forms

theorem cone_factor :
    f.cone.presentation.action.Equivariant k.cone.presentation.action (Ideal.Quotient.factorₐ K h) :=
  descend_equiv f.cone.presentation.equivariant k.cone.presentation.equivariant
    (Ideal.Quotient.mkₐ_surjective _ _) (fun _ => rfl)

theorem group_factor :
    f.group.presentation.action.Equivariant k.group.presentation.action
      (Ideal.Quotient.factorₐ K ((f.order_iff k).mp h)) :=
  descend_equiv f.group.presentation.equivariant k.group.presentation.equivariant
    (Ideal.Quotient.mkₐ_surjective _ _) (fun _ => rfl)

def coneRes : f.cone.ring →ₐ[K] k.cone.ring :=
  ((Ideal.Quotient.factorₐ K h).comp f.cone.ring.val).codRestrict _
    (fun a => Equivariant.on_first (f.cone_factor k h) a.property)

def groupRes : f.group.ring →ₐ[K] k.group.ring :=
  ((Ideal.Quotient.factorₐ K ((f.order_iff k).mp h)).comp f.group.ring.val).codRestrict _
    (fun a => Equivariant.on_first (f.group_factor k h) a.property)

theorem coneRes_ext (a : G.FirstExt) :
    f.coneRes k h (f.cone.fromExt a) = k.cone.fromExt a := rfl

theorem groupRes_tate (t : G.T) :
    f.groupRes k h (f.group.fromTate t) = k.group.fromTate t := rfl

theorem coneRes_equivariant :
    f.cone.representation.Equivariant k.cone.representation (f.coneRes k h) :=
  descend_equiv f.cone.ext_equiv k.cone.ext_equiv f.cone.onto (f.coneRes_ext k h)

theorem groupRes_equivariant :
    f.group.representation.Equivariant k.group.representation (f.groupRes k h) :=
  descend_equiv f.group.tate_equiv k.group.tate_equiv f.group.tate_onto (f.groupRes_tate k h)

theorem coneRes_onto : Function.Surjective (f.coneRes k h) := by
  intro b
  obtain ⟨a,rfl⟩ := k.cone.onto b
  exact ⟨_,f.coneRes_ext k h a⟩

theorem groupRes_onto : Function.Surjective (f.groupRes k h) := by
  intro b
  obtain ⟨t,rfl⟩ := k.group.tate_onto b
  exact ⟨_,f.groupRes_tate k h t⟩

theorem equiv_natural (a : f.cone.ring) :
    f.groupRes k h (f.equiv a) = k.equiv (f.coneRes k h a) := by
  obtain ⟨v,rfl⟩ := f.cone.onto a
  rw [f.equiv_spec,f.coneRes_ext,k.equiv_spec,f.groupRes_tate]

end Forms
end
end PhaseTwo.OrbitField

