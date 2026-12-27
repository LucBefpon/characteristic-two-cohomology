import PhaseTwo.OrbitFieldRestriction
import PhaseTwo.OrbitActual

/-!
# The splitting on forms of orbit closures

We use the image of the ambient evaluation to put a rational action on
each ring of infinitesimal invariants. Both actions commute with the
inclusions and the descended isomorphism is uniquely determined there.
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
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)

def ConeForm.representation : G.AlgebraAction c.ring :=
  (invariant_action c.onto c.rational).exists.choose

def GroupForm.representation : G.AlgebraAction g.ring :=
  (invariant_action g.onto g.rational).exists.choose

theorem ConeForm.inclusion : c.representation.Equivariant c.presentation.action c.ring.val :=
  (invariant_action c.onto c.rational).exists.choose_spec.1

theorem GroupForm.inclusion : g.representation.Equivariant g.presentation.action g.ring.val :=
  (invariant_action g.onto g.rational).exists.choose_spec.1

theorem ConeForm.ext_equiv : G.extAction.Equivariant c.representation c.fromExt :=
  (invariant_action c.onto c.rational).exists.choose_spec.2

theorem GroupForm.ext_equiv : G.extAction.Equivariant g.representation g.fromExt :=
  (invariant_action g.onto g.rational).exists.choose_spec.2

theorem GroupForm.tate_equiv : G.tateAction.Equivariant g.representation g.fromTate := by
  apply equivariant_action.mpr
  intro u t
  exact Subtype.ext ((Equivariant.on_rep g.inclusion u (g.fromTate t)).symm.trans (Equivariant.on_rep g.tate_rational u t))

def Forms.equiv : f.cone.ring ≃ₐ[K] f.group.ring :=
  (equiv_quotients f.cone.onto f.group.onto f.same_kernel).choose

theorem Forms.equiv_apply (a : G.FirstExt) :
    f.equiv (f.cone.fromExt a) = f.group.fromExt a :=
  (equiv_quotients f.cone.onto f.group.onto f.same_kernel).choose_spec a

theorem Forms.equiv_spec (a : G.FirstExt) :
    f.equiv (f.cone.fromExt a) = f.group.fromTate (splitting red a) :=
  f.equiv_apply a

theorem Forms.equiv_unique (e : f.cone.ring ≃ₐ[K] f.group.ring)
    (he : ∀ a, e (f.cone.fromExt a) = f.group.fromTate (splitting red a)) : e = f.equiv := by
  apply AlgEquiv.ext
  intro z
  obtain ⟨a,rfl⟩ := f.cone.onto z
  exact (he a).trans (f.equiv_spec a).symm

theorem Forms.rational :
    RationalIso f.cone.representation f.group.representation f.equiv :=
  rationalIso_of_equivariant
    (descend_equiv f.cone.ext_equiv f.group.ext_equiv f.cone.onto f.equiv_apply)

end
end PhaseTwo.OrbitField
