import CharTwo.BarAlternatePullback
import CharTwo.FirstModels

/-!
# Full self-Ext of the first kernel via any injective resolution

The functorial algebra identification is canonical for all choices
of augmented comparison, lifts the ordinary Hom cohomology and its
product, and carries the classes of exact sequences to composition.
-/

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Bar.Alternate Bar.Resolution
open Bar.Yoneda Bar.Yoneda.Extension

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (G : AffineGroup K A) {J : AffineGroup K B}
    (R S : Bar.Alternate.Model G.aug) {p q : ℕ}
attribute [local instance] finite_first finite_dist

/-- The derived comparison for an arbitrary resolution over the
first-kernel distribution algebra. -/
def alternateExt : G.FirstExt ≃ₐ[K] R.Ext := derived R

def alternateBar : G.H ≃ₐ[K] R.Ext := bar R

theorem alternateExt_degree (q : ℕ) :
    (G.FirstExtq q).map (G.alternateExt R).toLinearMap = R.grade q := derived_degree R _

theorem alternateBar_degree (q : ℕ) :
    (G.Hq q).map (G.alternateBar R).toLinearMap = R.grade q := bar_degree R _

theorem alternateExt_trans : (G.alternateExt R).trans (R.equiv S) = G.alternateExt S :=
  (standard G.aug).equiv_trans R S

theorem alternateExt_cls (u : (standard G.aug).Comparison R) (v : R.Comparison (standard G.aug))
    (F : chainMaps G.aug) :
    G.alternateExt R (homotopyClass G.aug F) = R.cls (u.conjugate v F) :=
  derived_cls R u v _

theorem alternateExt_iff (u : (standard G.aug).Comparison R) {F : chainMaps G.aug} {D : R.cycles}
    (hF : Raises G.aug F.val q) (hD : R.Raises R D.val q) :
    G.alternateExt R (homotopyClass G.aug F) = R.cls D ↔
      (standard G.aug).GradedHomotopic R q (u.map.comp F.val) (D.val.comp u.map) :=
  derived_iff R u hF hD

theorem alternateBar_cup (u : (standard G.aug).Comparison R) (v : R.Comparison (standard G.aug))
    (z w : Bar.cycles K G.Aug) :
    G.alternateBar R (Bar.cls K G.Aug (z*w)) =
      R.cls (u.conjugate v (liftCycles G.aug z) * u.conjugate v (liftCycles G.aug w)) :=
  bar_cup R u v z w

/-- Ordinary injective-resolution cohomology, identified with the
entire homogeneous summand in the normalized definition. -/
def alternateHom (q : ℕ) : G.FirstExtq q ≃ₗ[K] R.Cohomology q :=
  ((G.alternateExt R).toLinearEquiv.ofSubmodules _ _ (G.alternateExt_degree R q)).trans
    (R.cohomologyEquiv q)

theorem alternateHom_apply (x : G.FirstExtq q) :
    R.fromHom q (G.alternateHom R q x) = G.alternateExt R x.val :=
  R.fromHom_apply _

theorem alternateHom_product (x : G.FirstExtq p) (y : G.FirstExtq q) (z : G.FirstExtq (p+q))
    (hz : z.val = x.val * y.val) :
    G.alternateHom R (p+q) z = R.product (G.alternateHom R p x) (G.alternateHom R q y) := by
  apply R.fromHom_injective
  exact (G.alternateHom_apply R z).trans ((congrArg (G.alternateExt R) hz).trans
    (((G.alternateExt R).map_mul x.val y.val).trans
      ((congrArg₂ (· * ·) (G.alternateHom_apply R x) (G.alternateHom_apply R y)).symm.trans
        (R.fromHom_product (G.alternateHom R p x) (G.alternateHom R q y)).symm)))

def alternateExtension (q : ℕ) : G.YonedaDegree q ≃ R.Cohomology q :=
  (G.extensionClass q).trans (G.alternateHom R q).toEquiv

theorem alternateExtension_apply (x : G.YonedaDegree q) :
    R.fromHom q (G.alternateExtension R q x) =
      G.alternateExt R (G.extensionClass q x).val := G.alternateHom_apply R _

theorem alternateExtension_same (x y : Extension G.aug q) :
    G.alternateExtension R q x.project = G.alternateExtension R q y.project ↔ x.Same y :=
  (G.alternateExtension R q).injective.eq_iff.trans project_eq

theorem alternateExtension_product (x : Extension G.aug p) (y : Extension G.aug q) :
    G.alternateExtension R (p+q) (x.product y).project =
      R.product (G.alternateExtension R p x.project) (G.alternateExtension R q y.project) :=
  G.alternateHom_product R _ _ _ (G.extensionClass_product x y)

theorem alternateExtension_splice (x : Self G.aug p) (y : Self G.aug q) :
    R.fromHom _ (G.alternateExtension R _ (positive (x.splice y)).project) =
      R.fromHom _ (G.alternateExtension R _ (positive x).project) *
      R.fromHom _ (G.alternateExtension R _ (positive y).project) := by
  exact (G.alternateExtension_apply R (positive (x.splice y)).project).trans
    ((congrArg (G.alternateExt R) (G.extensionClass_splice x y)).trans
    (((G.alternateExt R).map_mul _ _).trans
      (congrArg₂ (· * ·) (G.alternateExtension_apply R (positive x).project)
        (G.alternateExtension_apply R (positive y).project)).symm))

theorem alternateExtension_baer (x y : Self G.aug p) :
    G.alternateExtension R _ (positive (x.baer y)).project =
      G.alternateExtension R _ (positive x).project +
      G.alternateExtension R _ (positive y).project := by
  apply R.fromHom_injective
  exact (G.alternateExtension_apply R (positive (x.baer y)).project).trans
    ((congrArg (G.alternateExt R) (G.extensionClass_baer x y)).trans
    (((G.alternateExt R).map_add _ _).trans
      ((congrArg₂ (· + ·) (G.alternateExtension_apply R (positive x).project)
        (G.alternateExtension_apply R (positive y).project)).symm.trans
        ((R.fromHom _).map_add _ _).symm)))

/-- No choice of an ambient module or decomposition is required
for the input resolution in the rational category. -/
def rationalResolutionExt (I : RationalTerms G.firstGroup) : G.FirstExt ≃ₐ[K] I.model.Ext :=
  G.alternateExt I.model

theorem rationalResolutionExt_grade (I : RationalTerms G.firstGroup) (q : ℕ) :
    (G.FirstExtq q).map (G.rationalResolutionExt I).toLinearMap = I.model.grade q :=
  G.alternateExt_degree I.model q

end
end CharTwo.AffineGroup
