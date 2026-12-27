import CharTwo.BarFiniteYonedaResolutionMap
import CharTwo.BarFiniteYonedaRationalNatural

/-!
# Comparing finite exact sequences with any finite injective resolution

This comparison is valid for every finite group scheme in characteristic
two. The source is the quotient by diagrams of finite representations.
The target uses the literal cochain spaces of finite intertwiners and
their kernel modulo image. Splice agrees with lifting and composition,
and any comparison of restricted resolutions computes pullback.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

variable [Module.Finite K A]
attribute [local instance] FiniteGroup.dualFinite
local notation "ε" => Dual.augmentation G

namespace FiniteResolution
variable (J : FiniteResolution G)


open _root_.CharTwo.Bar.Yoneda.Rational.Extension
variable [CharP K 2]

def totalYoneda : Graded G ≃ₐ[K] J.model.Ext :=
  (Graded.barAlgebra G).trans (Alternate.bar J.model)

def yoneda (q : ℕ) : Classes G q ≃ J.Cohomology q :=
  (Extension.bar G q).trans
    (((Alternate.bar J.model).toLinearEquiv.ofSubmodules _ _
      (Alternate.bar_degree J.model q)).toEquiv.trans (J.derived q).symm.toEquiv)

theorem toEnd_yoneda (x : Classes G q) :
    J.toEnd q (J.yoneda q x) = Alternate.bar J.model (Extension.bar G q x).val :=
  congrArg Subtype.val ((J.derived q).apply_symm_apply _)

theorem yoneda_incl (x : Classes G q) :
    J.toEnd q (J.yoneda q x) = J.totalYoneda (Graded.incl x) := by
  rw [J.toEnd_yoneda,totalYoneda,AlgEquiv.trans_apply,Graded.bar_incl]

theorem yoneda_realize (x : J.Cohomology q) :
    ∃ e : Extension G q, J.yoneda q e.project = x := by
  obtain ⟨a,rfl⟩ := (J.yoneda q).surjective x
  obtain ⟨e,rfl⟩ := Quotient.exists_rep a
  exact ⟨e,rfl⟩

theorem yoneda_equal (x y : Extension G q) :
    J.yoneda q x.project = J.yoneda q y.project ↔ ∃ r : Extension G q, x.Step r ∧ y.Step r :=
  (J.yoneda q).injective.eq_iff.trans (project_eq.trans ((same_iff x y).trans (common_iff x y)))

theorem yoneda_product (x : Extension G p) (y : Extension G q) :
    J.yoneda (p+q) (x.product y).project =
      J.product (J.yoneda p x.project) (J.yoneda q y.project) := by
  apply J.toEnd_injective
  rw [J.toEnd_product,J.yoneda_incl,J.yoneda_incl,J.yoneda_incl,Graded.incl_product,map_mul]

theorem yoneda_sum (x y : Extension G q) :
    J.yoneda q (x.sum y).project = J.yoneda q x.project + J.yoneda q y.project := by
  apply J.toEnd_injective
  rw [map_add,J.yoneda_incl,J.yoneda_incl,J.yoneda_incl,Graded.incl_sum,map_add]

theorem yoneda_splice (x : Self G p) (y : Self G q) :
    J.toEnd _ (J.yoneda _ (positive (x.splice y)).project) =
      J.toEnd _ (J.yoneda _ (positive x).project) * J.toEnd _ (J.yoneda _ (positive y).project) := by
  rw [J.yoneda_incl,J.yoneda_incl,J.yoneda_incl,Graded.incl_splice,map_mul]

theorem yoneda_baer (x y : Self G p) :
    J.yoneda _ (positive (x.baer y)).project =
      J.yoneda _ (positive x).project + J.yoneda _ (positive y).project :=
  J.yoneda_sum (positive x) (positive y)

theorem yoneda_lift (x : Extension G p) (y : Extension G q) (z : J.cocycles p) (w : J.cocycles q)
    (hz : J.yoneda p x.project = J.cls p z) (hw : J.yoneda q y.project = J.cls q w)
    (T : J.Shift p) (hT : J.Lifts T z) :
    J.yoneda (p+q) (x.product y).project = J.cls (p+q) (J.post T w) := by
  rw [J.yoneda_product,hz,hw,J.product_lift z w T hT]

variable {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}
    [Module.Finite K B] (f : G.Hom H) (I : FiniteResolution H)

theorem pull_totalYoneda (x : Graded H) :
    J.totalYoneda (Graded.restrict f x) =
      Alternate.Pullback.derivedMap f I.model J.model (I.totalYoneda x) := by
  rw [totalYoneda,totalYoneda,AlgEquiv.trans_apply,AlgEquiv.trans_apply,Graded.bar_restrict]
  exact (Alternate.Restriction.transport_bar f.dual I.model J.model f.dual_aug _).symm

theorem pull_yoneda (x : Classes H q) :
    pull f I J q (I.yoneda q x) = J.yoneda q (restrictDegree f x) := by
  apply J.toEnd_injective
  rw [pull_derived,J.yoneda_incl,I.yoneda_incl,← Graded.restrict_incl,J.pull_totalYoneda f I]

theorem comparison_yoneda (x : Extension H q) (z : I.cocycles q)
    (hz : I.yoneda q x.project = I.cls q z) (T : Comparison f I J) :
    J.yoneda q (x.restrict f).project = J.cls q (T.onCycle z) := by
  rw [← restrictDegree_project,← J.pull_yoneda f I,hz,pull_class f I J T]

end FiniteResolution

end
end CharTwo.Bar.Yoneda.Rational
