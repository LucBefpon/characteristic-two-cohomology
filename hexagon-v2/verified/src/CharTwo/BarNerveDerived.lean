import CharTwo.BarNerveAction
import CharTwo.DerivedNaturality
import CharTwo.ActionPullback

/-!
# Rational, graded comparison with derived endomorphisms
The action on the regular quotient is the one induced by the
inhomogeneous formulas. The comparison is natural in the group.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

theorem regularBar_rational : RationalIso G.regularAction G.cupAction G.regularBar :=
  rationalIso_of_equivariant G.regularBar_equivariant

theorem regularExt_action (u : G.Dual) (x : G.FirstRegularH) :
    G.regularExt (G.regularAction.rep.action u x) =
      G.extAction.rep.action u (G.regularExt x) := by
  rw [regularExt, AlgEquiv.trans_apply, regularAction_bar, AlgEquiv.trans_apply, ext_action]

theorem regularExt_rational : RationalIso G.regularAction G.extAction G.regularExt :=
  rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr
    (fun u x => (G.regularExt_action u x).symm))

theorem regularExt_test (g : G.Point R) (u : R →ₗ[K] K) (z : G.FirstCocycles) :
    G.extAction.rep.action (Dual.ofLin G (u.comp g.eval.toLinearMap))
      (G.regularExt (G.firstClass z)) =
      G.regularExt (G.firstClass (G.nerveCycle (Dual.ofLin G (u.comp g.eval.toLinearMap)) z)) := by
  rw [← regularExt_action, regularAction_class]

theorem regularAction_frobenius (s : G.Smooth) :
    ∃! X : G.frobeniusTwist.AlgebraAction G.FirstRegularH,
      G.regularAction.Over X G.relativeFrobenius (AlgHom.id K G.FirstRegularH) := by
  apply (G.regularAction.frobenius_factor_iff s).mp
  apply (Representation.factors_iff_lie _ s).mpr
  intro x v
  apply G.regularBar.injective
  rw [regularAction_bar, show G.cupAction.rep.action v.val (G.regularBar x) = 0 from
    G.cup_deriv_zero v _, map_zero]

namespace Hom
variable {G} {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {J : AffineGroup K B} (φ : G.Hom J)

/-- Over the homomorphism of acting groups, the regular-function
pullback intertwines the two scheme actions on cohomology. -/
theorem regularAction_over : G.regularAction.Over J.regularAction φ φ.pullRegularH := by
  apply AlgebraAction.over_action.mpr
  intro u x
  obtain ⟨z,rfl⟩ := J.firstClass_surjective x
  rw [pullRegularH_class, regularAction_class, regularAction_class, pullRegularH_class]
  apply congrArg G.firstClass
  exact Subtype.ext (φ.pullNerve_operator u z.val)

end Hom

end
end CharTwo.AffineGroup
