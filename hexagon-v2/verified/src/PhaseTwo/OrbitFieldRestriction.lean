import PhaseTwo.OrbitFieldAction
import PhaseTwo.OrbitFieldVertex

/-! # The actual evaluation maps on any form of a geometric orbit closure -/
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

abbrev ConeForm.ring := c.presentation.action.firstInvariants
abbrev GroupForm.ring := g.presentation.action.firstInvariants

def ConeForm.fromExt : G.FirstExt →ₐ[K] c.ring :=
  ((Presentation.restriction K I).comp (onCone red)).codRestrict _
    (fun a => Equivariant.on_first c.presentation.equivariant (red.extEvaluation a).property)

def GroupForm.fromTate : G.T →ₐ[K] g.ring :=
  ((Presentation.restriction K J).comp G.evalT).codRestrict _
    (fun t => Equivariant.on_first g.presentation.equivariant (G.evalT_invariant red.smooth t))

def GroupForm.fromExt : G.FirstExt →ₐ[K] g.ring :=
  g.fromTate.comp (splitting red).toAlgHom

theorem ConeForm.fromExt_val (a : G.FirstExt) :
    (c.fromExt a).val = Presentation.restriction K I (onCone red a) := rfl

theorem GroupForm.fromTate_val (t : G.T) :
    (g.fromTate t).val = Presentation.restriction K J (G.evalT t) := rfl

theorem GroupForm.fromExt_val (a : G.FirstExt) :
    (g.fromExt a).val = Presentation.restriction K J (onGroup red a) := rfl

theorem ConeForm.onto : Function.Surjective c.fromExt := by
  intro a
  have h := c.restriction
  rw [← first_eq_lie,← first_eq_lie] at h
  obtain ⟨b,hb,he⟩ := h.ge a.property
  obtain ⟨v,hv⟩ := red.extEvaluation.surjective ⟨b,hb⟩
  exact ⟨v,Subtype.ext ((congrArg (Presentation.restriction K I) (congrArg Subtype.val hv)).trans he)⟩

theorem GroupForm.tate_onto : Function.Surjective g.fromTate := by
  intro a
  have h := g.restriction
  rw [← first_eq_lie,← first_eq_lie] at h
  obtain ⟨b,hb,he⟩ := h.ge a.property
  obtain ⟨t,ht⟩ := red.tateEvaluation.surjective ⟨b,hb⟩
  exact ⟨t,Subtype.ext ((congrArg (Presentation.restriction K J) (congrArg Subtype.val ht)).trans he)⟩

theorem GroupForm.onto : Function.Surjective g.fromExt :=
  g.tate_onto.comp (splitting red).surjective

theorem ConeForm.zero (a : G.FirstExt) : c.fromExt a = 0 ↔ onCone red a ∈ I := by
  rw [← Subtype.val_inj,fromExt_val]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem GroupForm.zero (a : G.FirstExt) : g.fromExt a = 0 ↔ onGroup red a ∈ J := by
  rw [← Subtype.val_inj,fromExt_val]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem Forms.same_kernel (a : G.FirstExt) : f.cone.fromExt a = 0 ↔ f.group.fromExt a = 0 := by
  rw [ConeForm.zero,GroupForm.zero,f.on_mem]

theorem ConeForm.rational : G.extAction.Equivariant c.presentation.action (c.ring.val.comp c.fromExt) :=
  equiv_comp (cone_equivariant red) c.presentation.equivariant

theorem GroupForm.rational :
    G.extAction.Equivariant g.presentation.action (g.ring.val.comp g.fromExt) :=
  equiv_comp (group_equivariant red) g.presentation.equivariant

theorem GroupForm.tate_rational :
    G.tateAction.Equivariant g.presentation.action (g.ring.val.comp g.fromTate) :=
  equiv_comp (G.evalT_rational red.smooth) g.presentation.equivariant

end
end PhaseTwo.OrbitField
