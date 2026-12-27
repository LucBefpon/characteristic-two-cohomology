import PhaseTwo.OrbitFieldChainForms

/-! # The common image description gives exactly Theorem C's splitting isomorphism -/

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


variable (h : Paired red p q)
include h

theorem splitting_pull (a : f.cone.ring) :
    pull (G.involutionAction red.smooth) q (f.equiv a).val =
      pull (G.coneAction red.smooth) p a.val := by
  obtain ⟨b,rfl⟩ := f.cone.onto a
  rw [f.equiv_apply]
  change pull _ _ (res (G.involutionAction red.smooth) q (onGroup red b)) =
    pull _ _ (res (G.coneAction red.smooth) p (onCone red b))
  rw [pull_res,pull_res]
  exact (OrbitField.paired_orbit h b).symm

theorem splitting_unique (e : f.cone.ring ≃ₐ[K] f.group.ring)
    (he : ∀ a, pull (G.involutionAction red.smooth) q (e a).val =
      pull (G.coneAction red.smooth) p a.val) : e = f.equiv := by
  apply AlgEquiv.ext
  intro a
  exact Subtype.ext (pull_injective _ _ ((he a).trans (splitting_pull f h a).symm))

theorem splitting_twist (a : f.cone.ring) :
    (groupEquiv f (f.equiv a)).val = (coneEquiv f a).val := by
  apply G.relativeFrobenius_injective red.smooth
  rw [groupEquiv_pull,coneEquiv_pull,splitting_pull f h]

theorem splitting_eq : f.equiv =
    ((coneEquiv f).trans (Subalgebra.equivOfEq _ _ (paired_twist h))).trans
      (groupEquiv f).symm := by
  apply AlgEquiv.ext
  intro a
  apply (groupEquiv f).injective
  rw [AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
  exact Subtype.ext (splitting_twist f h a)

end
end PhaseTwo.OrbitFieldChain
