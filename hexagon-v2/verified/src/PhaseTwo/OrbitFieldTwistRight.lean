import PhaseTwo.OrbitFieldTwistTranslationEquiv
import PhaseTwo.OrbitFieldChainSplitting

/-! # The action for a single rational representative agrees with translation -/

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

    {p : G.Cone →ₐ[K] K} {q : G.Involutions →ₐ[K] K}
    (m : ConeForm red (ideal (G.coneAction red.smooth) p) x)
    (n : GroupForm red (ideal (G.involutionAction red.smooth) q) x)
    (f : Forms red (ideal (G.coneAction red.smooth) p)
      (ideal (G.involutionAction red.smooth) q) x)
open OrbitFieldChain


abbrev orbitTranslation (X : G.AlgebraAction B) (a : B →ₐ[K] K) :
    G.frobeniusTwist.AlgebraAction (twistRight X a) :=
  translation G.frobeniusTwist (twistSubgroup X a).ideal

theorem ConeForm.at_mark : m.presentation.action = action (G.coneAction red.smooth) p :=
  equal_of_coaction (action_unique _ _ _ m.presentation.equivariant)

theorem GroupForm.at_mark : n.presentation.action = action (G.involutionAction red.smooth) q :=
  equal_of_coaction (action_unique _ _ _ n.presentation.equivariant)

theorem ConeForm.ring_at_mark : m.ring =
    (action (G.coneAction red.smooth) p).lieInvariants := by rw [ring,m.at_mark,first_eq_lie]

theorem GroupForm.ring_at_mark : n.ring =
    (action (G.involutionAction red.smooth) q).lieInvariants := by rw [ring,n.at_mark,first_eq_lie]

def ConeForm.rightEquiv : m.ring ≃ₐ[K] twistRight (G.coneAction red.smooth) p :=
  (Subalgebra.equivOfEq _ _ m.ring_at_mark).trans (OrbitFieldChain.cone red p).twistEquiv

def GroupForm.rightEquiv : n.ring ≃ₐ[K] twistRight (G.involutionAction red.smooth) q :=
  (Subalgebra.equivOfEq _ _ n.ring_at_mark).trans (OrbitFieldChain.group red q).twistEquiv

theorem ConeForm.right_pull (a : m.ring) :
    G.relativeFrobenius.pull (m.rightEquiv a).val = OrbitFieldChain.pull (G.coneAction red.smooth) p a.val :=
  (OrbitFieldChain.cone red p).twistEquiv_pull ((Subalgebra.equivOfEq _ _ m.ring_at_mark) a)

theorem GroupForm.right_pull (a : n.ring) :
    G.relativeFrobenius.pull (n.rightEquiv a).val =
      OrbitFieldChain.pull (G.involutionAction red.smooth) q a.val :=
  (OrbitFieldChain.group red q).twistEquiv_pull ((Subalgebra.equivOfEq _ _ n.ring_at_mark) a)

end
end PhaseTwo.OrbitField
