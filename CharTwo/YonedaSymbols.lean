import CharTwo.DerivedQuotient
import CharTwo.DerivedNaturality
import CharTwo.BarYoneda

/-!
# The symbol theorem with classes of exact sequences

These give explicit degreewise bijections from the quotients of fixed
functions by higher order and transfers to classes of extensions. The
identification of products is tested on the actual splice operation.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Bar.Yoneda Bar.Yoneda.Extension Symbol Frontier.Tate

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}
  {p q : ℕ}
attribute [local instance] finite_first finite_dist

variable (G)

/-- Degreewise passage from an extension class to the corresponding
derived endomorphism of the trivial module. -/
def extensionClass (q : ℕ) : G.YonedaDegree q ≃ ↥(G.FirstExtq q) :=
  (G.yonedaDegree q).trans
    (G.barExt.toLinearEquiv.ofSubmodules _ _ (G.barExt_degree q)).toEquiv

theorem extensionClass_val (x : G.YonedaDegree q) :
    (G.extensionClass q x).val = G.yonedaDerived (Total.incl x) := by
  change G.barExt (G.yonedaDegree q x).val = G.barExt (G.yonedaBar (Total.incl x))
  rw [G.yoneda_incl]

theorem extensionClass_cycle (x : Extension G.aug q) (z : Cycle G.aug) (h : x.Checks z) :
    G.extComparison (G.extensionClass q x.project).val =
      G.polyD.cls (Bar.diagonalCycles G.model.v G.polyD G.model.squareCompatible z) := by
  rw [G.extensionClass_val,G.yoneda_derived_cycle x z h,G.extComparison_cls]

theorem extensionClass_same (x y : Extension G.aug q) :
    (G.extensionClass q x.project).val = (G.extensionClass q y.project).val ↔ x.Same y := by
  rw [← Subtype.ext_iff,(G.extensionClass q).injective.eq_iff,project_eq]

theorem extensionClass_splice (x : Self G.aug p) (y : Self G.aug q) :
    (G.extensionClass _ (positive (x.splice y)).project).val =
      (G.extensionClass _ (positive x).project).val *
      (G.extensionClass _ (positive y).project).val := by
  exact (G.extensionClass_val _).trans ((congrArg G.yonedaDerived (Total.incl_splice x y)).trans
    ((G.yonedaDerived.map_mul _ _).trans (congrArg₂ (· * ·)
      (G.extensionClass_val _).symm (G.extensionClass_val _).symm)))

theorem extensionClass_baer (x y : Self G.aug p) :
    (G.extensionClass _ (positive (x.baer y)).project).val =
      (G.extensionClass _ (positive x).project).val +
      (G.extensionClass _ (positive y).project).val := by
  exact (G.extensionClass_val _).trans ((congrArg G.yonedaDerived (Total.incl_baer x y)).trans
    ((G.yonedaDerived.map_add _ _).trans (congrArg₂ (· + ·)
      (G.extensionClass_val _).symm (G.extensionClass_val _).symm)))


theorem extensionClass_product (x : Extension G.aug p) (y : Extension G.aug q) :
    (G.extensionClass _ (x.product y).project).val =
      (G.extensionClass p x.project).val * (G.extensionClass q y.project).val := by
  exact (G.extensionClass_val _).trans ((congrArg G.yonedaDerived (Total.incl_product x y)).trans
    ((G.yonedaDerived.map_mul _ _).trans (congrArg₂ (· * ·)
      (G.extensionClass_val _).symm (G.extensionClass_val _).symm)))

variable {G}

theorem Hom.pullExt_yoneda (f : G.Hom J) (x : J.YonedaExt) :
    f.pullExt (J.yonedaDerived x) = G.yonedaDerived (f.pullYoneda x) := by
  change f.pullExt (J.barExt (J.yonedaBar x)) = G.barExt (G.yonedaBar (f.pullYoneda x))
  rw [f.pullExt_barExt,f.pullYoneda_natural]

theorem Hom.pullExt_sequence (f : G.Hom J) (x : Extension J.aug q) :
    f.pullExt (J.extensionClass q x.project).val =
      (G.extensionClass q (x.restrict f.first.dual f.first.dual_aug).project).val := by
  rw [extensionClass_val,extensionClass_val,f.pullExt_yoneda,f.pullYoneda_sequence]

namespace Reductive
variable (h : G.Reductive)

/-- The degreewise correspondence with the quotient of genuine exact
sequences by diagrams fixing the two trivial endpoints. -/
def orderYoneda (q : ℕ) : G.orderQuotient q ≃ G.YonedaDegree q :=
  (h.orderExt q).toEquiv.trans (G.extensionClass q).symm

theorem orderYoneda_class (q : ℕ) (x : G.T) (hx : x ∈ G.F q) :
    (G.extensionClass q (h.orderYoneda q (G.orderClass q x (G.orderSpace_mem.mpr hx)))).val =
      h.extSymbol (term G.F q x hx) := by
  rw [orderYoneda,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact h.orderExt_class q x hx

theorem orderYoneda_formula (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.extComparison (G.extensionClass q (h.orderYoneda q (G.orderClass q
      (Symbol.cls G.σ.toRingHom a) (G.orderSpace_mem.mpr (cls_mem_F ha))))).val =
      G.polyD.cls (G.initialCycle h.smooth a ha) := by
  rw [h.orderYoneda_class q _ (cls_mem_F ha),h.extSymbol_formula]

end Reductive
end
end CharTwo.AffineGroup
