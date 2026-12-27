import PhaseTwo.OrbitFieldChainDominant
import PhaseTwo.OrbitFieldChain
import CharTwo.BarFrobeniusGroup

/-! # An unconditional invariant-ring formula using the relative Frobenius image subgroup -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable [CharP K 2] (X : G.AlgebraAction B) (p : B →ₐ[K] K)


/-- Scheme-theoretic image in the Frobenius twist, taken before reduction. -/
abbrev twistSubgroup : G.frobeniusTwist.SubgroupEquations :=
  schemeImage (G.relativeFrobenius.comp (X.schemeStabilizer p).incl)

abbrev twistRight : Subalgebra K (Relative.Twist K A) :=
  right G.frobeniusTwist (twistSubgroup X p).ideal

theorem twist_ideal : (twistSubgroup X p).ideal =
    (X.schemeStabilizer p).ideal.comap G.relativeFrobenius.pull.toRingHom :=
  image_ideal _ _

theorem twist_fixed (a : Relative.Twist K A) :
    a ∈ twistRight X p ↔ (twistSubgroup X p).incl.RightFixed a :=
  right_iff _ a

variable [Algebra.FiniteType K A] {X p} (h : Display X p)

include h in
theorem Display.twist : invariant X p = (twistRight X p).map G.relativeFrobenius.pull := by
  rw [h.scheme,twistRight,twist_ideal,dominant_map _ (G.relativeFrobenius_injective h.smooth),
    G.relativeFrobenius_range]

include h in
theorem Display.twist_mem (a : Relative.Twist K A) :
    G.relativeFrobenius.pull a ∈ invariant X p ↔
      (twistSubgroup X p).incl.RightFixed a := by
  rw [h.twist,← twist_fixed]
  constructor
  · rintro ⟨b,hb,he⟩
    exact (G.relativeFrobenius_injective h.smooth he) ▸ hb
  exact fun ha => ⟨a,ha,rfl⟩

/-- The equality of images realizes an actual K-algebra isomorphism. -/
def Display.twistEquiv :
    (OrbitField.action X p).lieInvariants ≃ₐ[K] twistRight X p :=
  let f := AlgEquiv.ofInjective ((pull X p).comp (OrbitField.action X p).lieInvariants.val)
    (h.injective.comp Subtype.val_injective)
  let g := AlgEquiv.ofInjective (G.relativeFrobenius.pull.comp (twistRight X p).val)
    ((G.relativeFrobenius_injective h.smooth).comp Subtype.val_injective)
  (f.trans (Subalgebra.equivOfEq _ _ (h.twist.trans (Subalgebra.range_comp_val _ _).symm))).trans g.symm

theorem Display.twistEquiv_pull (b : (OrbitField.action X p).lieInvariants) :
    G.relativeFrobenius.pull (h.twistEquiv b).val = pull X p b.val := by
  let g := AlgEquiv.ofInjective (G.relativeFrobenius.pull.comp (twistRight X p).val)
    ((G.relativeFrobenius_injective h.smooth).comp Subtype.val_injective)
  let y : (G.relativeFrobenius.pull.comp (twistRight X p).val).range :=
    ⟨pull X p b.val,(show invariant X p = _ from
      h.twist.trans (Subalgebra.range_comp_val _ _).symm).le ⟨b,rfl⟩⟩
  exact congrArg Subtype.val (g.apply_symm_apply y)

end
end PhaseTwo.OrbitFieldChain
