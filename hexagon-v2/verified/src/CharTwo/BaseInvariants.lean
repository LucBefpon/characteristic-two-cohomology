import CharTwo.GeoBase

/-!
# Base change of the reduced coordinates and first-kernel invariants

All scalar-extension maps below are the actual pullbacks on the two
reduced loci, or their restrictions to the invariant subalgebras.
The established comparisons imply that these restricted maps give
isomorphisms after tensoring. L is an arbitrary field extension.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup Symbol Frontier.Tate

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {J : AffineGroup K B}

open scoped TensorProduct
open Algebra.TensorProduct

variable {L : Type} [Field L] [Algebra K L]


theorem Scalar.Extends.square {D E : Type} [CommRing D] [Algebra L D] [CommRing E] [Algebra L E]
    {i : B →+* D} {j : C →+* E} (hi : Extends K L i) (hj : Extends K L j)
    (f : B →ₐ[K] C) (g : D →ₐ[L] E) (h : ∀ x, g (i x) = j (f x)) :
    g.comp hi.equiv.toAlgHom = hj.equiv.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id L L) f) := by
  let : Algebra K E := Algebra.compHom E (algebraMap K L)
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply Scalar.ext L
  intro b
  rw [AlgHom.comp_apply,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,map_one,AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_toAlgHom,hi.equiv_one,hj.equiv_one,h]

namespace AffineGroup.Reductive
variable [CharP K 2] [Algebra.FiniteType K A] (h : G.Reductive)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

include h in
theorem cone_extends : Scalar.Extends K L (G.scalarCone L h.smooth) := by
  let := (Geometric.reductions (R := L) h).1
  exact G.scalarCone_extends L h.smooth

omit [CharP L 2] in
include h in
theorem involutions_extend : Scalar.Extends K L (G.scalarI L) := by
  let := (Geometric.reductions (R := L) h).2
  exact G.scalarI_extends L

def scalarConeFirst : (G.coneAction h.smooth).firstInvariants →+*
    ((G.extendField L).coneAction (h.extendField L).smooth).firstInvariants :=
  ((G.scalarCone L h.smooth).comp (G.coneAction h.smooth).firstInvariants.val.toRingHom).codRestrict _
    fun x => by
      let := (Geometric.reductions (R := L) h).1
      exact G.scalarCone_first L h.smooth x.property

def scalarIFirst : (G.involutionAction h.smooth).firstInvariants →+*
    ((G.extendField L).involutionAction (h.extendField L).smooth).firstInvariants :=
  ((G.scalarI L).comp (G.involutionAction h.smooth).firstInvariants.val.toRingHom).codRestrict _
    fun x => by
      let := (Geometric.reductions (R := L) h).2
      exact G.scalarI_first L h.smooth x.property

theorem scalarConeFirst_val (x : (G.coneAction h.smooth).firstInvariants) :
    (h.scalarConeFirst L x).val = G.scalarCone L h.smooth x.val := rfl

theorem scalarIFirst_val (x : (G.involutionAction h.smooth).firstInvariants) :
    (h.scalarIFirst L x).val = G.scalarI L x.val := rfl

theorem scalarConeFirst_eval (x : G.H) :
    (G.extendField L).evalHFirst (h.extendField L).smooth (G.scalarH L h.smooth x) =
      h.scalarConeFirst L (G.evalHFirst h.smooth x) :=
  Subtype.ext (G.scalarCone_eval L h.smooth x).symm

theorem scalarIFirst_eval (x : G.T) :
    (G.extendField L).evalTFirst (h.extendField L).smooth (G.scalarT L x) =
      h.scalarIFirst L (G.evalTFirst h.smooth x) :=
  Subtype.ext (G.scalarI_eval L x).symm

theorem coneFirst_extends : Scalar.Extends K L (h.scalarConeFirst L) :=
  (G.scalarH_extends L h.smooth).transport
    (AlgEquiv.ofBijective _ ((theoremAFields K).at_group G h).cohomology.bijective)
    (AlgEquiv.ofBijective _ ((theoremAFields L).at_group _ (h.extendField L)).cohomology.bijective)
    (h.scalarConeFirst_eval L)

theorem involutionFirst_extends : Scalar.Extends K L (h.scalarIFirst L) :=
  (G.scalarT_extends L).transport
    (AlgEquiv.ofBijective _ ((theoremAFields K).at_group G h).tate.bijective)
    (AlgEquiv.ofBijective _ ((theoremAFields L).at_group _ (h.extendField L)).tate.bijective)
    (h.scalarIFirst_eval L)

end AffineGroup.Reductive
end
end CharTwo
