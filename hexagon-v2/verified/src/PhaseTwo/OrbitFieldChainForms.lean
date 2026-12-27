import PhaseTwo.OrbitFieldChainPaired
import PhaseTwo.OrbitFieldSplitting

/-! # The image-group isomorphisms on the actual invariant algebras of rational forms -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry LineField
variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}
open SquarePair
variable {p : G.Cone →ₐ[K] K} {q : G.Involutions →ₐ[K] K}
variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    (f : OrbitField.Forms red (ideal (G.coneAction red.smooth) p)
      (ideal (G.involutionAction red.smooth) q) x)


theorem cone_ring :
    f.cone.ring = (OrbitField.action (G.coneAction red.smooth) p).lieInvariants := by
  have e := equal_of_coaction (OrbitField.action_unique (G.coneAction red.smooth) p
    f.cone.presentation.action f.cone.presentation.equivariant)
  rw [OrbitField.ConeForm.ring,e,first_eq_lie]

theorem group_ring :
    f.group.ring = (OrbitField.action (G.involutionAction red.smooth) q).lieInvariants := by
  have e := equal_of_coaction (OrbitField.action_unique (G.involutionAction red.smooth) q
    f.group.presentation.action f.group.presentation.equivariant)
  rw [OrbitField.GroupForm.ring,e,first_eq_lie]

def coneEquiv : f.cone.ring ≃ₐ[K] twistRight (G.coneAction red.smooth) p :=
  (Subalgebra.equivOfEq _ _ (cone_ring f)).trans (cone red p).twistEquiv

def groupEquiv : f.group.ring ≃ₐ[K] twistRight (G.involutionAction red.smooth) q :=
  (Subalgebra.equivOfEq _ _ (group_ring f)).trans (group red q).twistEquiv

theorem coneEquiv_pull (a : f.cone.ring) :
    G.relativeFrobenius.pull (coneEquiv f a).val = pull (G.coneAction red.smooth) p a.val :=
  (cone red p).twistEquiv_pull ((Subalgebra.equivOfEq _ _ (cone_ring f)) a)

theorem groupEquiv_pull (a : f.group.ring) :
    G.relativeFrobenius.pull (groupEquiv f a).val = pull (G.involutionAction red.smooth) q a.val :=
  (group red q).twistEquiv_pull ((Subalgebra.equivOfEq _ _ (group_ring f)) a)

end
end PhaseTwo.OrbitFieldChain
