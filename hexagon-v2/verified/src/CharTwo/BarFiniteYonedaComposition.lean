import CharTwo.BarFiniteYonedaCohomology
import CharTwo.BarFiniteYonedaShift

/-!
# Computing the product inside the finite category

Lift the left cocycle to a family of equivariant maps of finite
terms. Postcomposing the right cocycle with that family computes the
Yoneda product, for every lift. No infinite-dimensional term occurs
in the data required for the formula.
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


def post (T : J.Shift p) (w : J.cocycles q) : J.cocycles (p+q) :=
  ⟨⟨(T.map q).comp w.val.val,by
    apply (Comodule.intertwines_iff _ _ _).mpr
    intro u c
    exact ((Comodule.intertwines_iff _ _ _).mp (T.equivariant q) u _).trans
      (congrArg (T.map q) ((Comodule.intertwines_iff _ _ _).mp w.val.property u c))⟩,by
    refine LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.ext fun c => ?_))
    change J.d (p+q) (T.map q (w.val.val c)) = 0
    rw [T.chain,J.closed w c,map_zero]⟩

theorem post_apply (T : J.Shift p) (w : J.cocycles q) (c : Ground ε) :
    (J.post T w).val.val c = T.map q (w.val.val c) := rfl

def Lifts (T : J.Shift p) (z : J.cocycles p) : Prop := ∀ c, T.map 0 (J.start c) = z.val.val c

variable [CharP K 2]

theorem exists_lift (z : J.cocycles p) : ∃ T : J.Shift p, J.Lifts T z := by
  obtain ⟨F,hF,he,_⟩ := J.lift z
  refine ⟨J.shift F hF,fun c => J.all.inclusion_injective p ?_⟩
  exact (J.component_apply F hF 0 (J.start c)).trans (he c)

def product (x : J.Cohomology p) (y : J.Cohomology q) : J.Cohomology (p+q) :=
  (J.derived (p+q)).symm ⟨(J.derived p x).val * (J.derived q y).val,
    J.model.mul_mem_grade (J.derived p x).property (J.derived q y).property⟩

theorem product_derived (x : J.Cohomology p) (y : J.Cohomology q) :
    (J.derived (p+q) (J.product x y)).val = (J.derived p x).val * (J.derived q y).val :=
  congrArg Subtype.val ((J.derived (p+q)).apply_symm_apply _)

theorem product_lift (z : J.cocycles p) (w : J.cocycles q) (T : J.Shift p) (hT : J.Lifts T z) :
    J.product (J.cls p z) (J.cls q w) = J.cls (p+q) (J.post T w) := by
  apply (J.derived (p+q)).injective
  apply Subtype.ext
  rw [J.product_derived]
  exact (J.composition z w T.cycle T.linear_degree
    (fun c => (T.cycle_apply 0 (J.start c)).trans (congrArg (J.all.inclusion p) (hT c)))
    (J.post T w) (fun c => (T.cycle_apply q (w.val.val c)).symm)).symm

theorem product_any (x : J.Cohomology p) (y : J.Cohomology q) :
    ∃ (z : J.cocycles p) (w : J.cocycles q), J.cls p z = x ∧ J.cls q w = y ∧
    (∃ T : J.Shift p, J.Lifts T z) ∧
      ∀ T : J.Shift p, J.Lifts T z → J.product x y = J.cls (p+q) (J.post T w) := by
  obtain ⟨z,rfl⟩ := J.cls_surjective p x
  obtain ⟨w,rfl⟩ := J.cls_surjective q y
  exact ⟨z,w,rfl,rfl,J.exists_lift z,J.product_lift z w⟩

end FiniteResolution

end
end CharTwo.Bar.Yoneda.Rational
