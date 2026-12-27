import PhaseTwo.OrbitFieldTwistRight

/-! # A rational G-twist isomorphism with the orbit-image algebra, including the splitting -/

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


theorem ConeForm.right_rational : RationalIso m.twist
    (orbitTranslation (G.coneAction red.smooth) p) m.rightEquiv := by
  have he : m.presentation.action.Equivariant G.leftRegular
      (OrbitFieldChain.pull (G.coneAction red.smooth) p) := by
    rw [m.at_mark]
    exact orbit_equivariant _ _
  exact translation_equiv red.smooth m.factor (equiv_comp m.inclusion he) _ m.right_pull

theorem GroupForm.right_rational : RationalIso n.twist
    (orbitTranslation (G.involutionAction red.smooth) q) n.rightEquiv := by
  have he : n.presentation.action.Equivariant G.leftRegular
      (OrbitFieldChain.pull (G.involutionAction red.smooth) q) := by
    rw [n.at_mark]
    exact orbit_equivariant _ _
  exact translation_equiv red.smooth n.factor (equiv_comp n.inclusion he) _ n.right_pull

theorem Forms.right_rational (h : SquarePair.Paired red p q) :
    RationalIso f.cone.twist (orbitTranslation (G.coneAction red.smooth) p) (coneEquiv f) ∧
    RationalIso f.group.twist (orbitTranslation (G.involutionAction red.smooth) q) (groupEquiv f) ∧
    (∀ a, (groupEquiv f (f.equiv a)).val = (coneEquiv f a).val) :=
  ⟨f.cone.right_rational,f.group.right_rational,splitting_twist f h⟩

theorem Forms.rational_transport (h : SquarePair.Paired red p q) :
    RationalIso (orbitTranslation (G.coneAction red.smooth) p)
      (orbitTranslation (G.involutionAction red.smooth) q)
      (Subalgebra.equivOfEq _ _ (paired_twist h)) ∧
    f.equiv = ((f.cone.rightEquiv).trans (Subalgebra.equivOfEq _ _ (paired_twist h))).trans
      f.group.rightEquiv.symm := by
  refine ⟨rationalIso_of_equivariant <| equivariant_action.mpr ?_,splitting_eq f h⟩
  intro u a
  apply Subtype.ext
  exact (Equivariant.on_rep (translation_inclusion G.frobeniusTwist
      (twistSubgroup (G.involutionAction red.smooth) q).ideal) u
      ((Subalgebra.equivOfEq _ _ (paired_twist h)) a)).symm.trans
    (Equivariant.on_rep (translation_inclusion G.frobeniusTwist
      (twistSubgroup (G.coneAction red.smooth) p).ideal) u a)

end
end PhaseTwo.OrbitField
