import CharTwo.BarFiniteYonedaComparison

/-!
# Restriction on cohomology computed term by term

Any comparison of the two finite rational resolutions gives the same
map by postcomposition on cocycles. This map preserves products and
agrees with restriction of derived endomorphisms.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

namespace FiniteResolution
open Alternate.Restriction
variable {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}
    [Module.Finite K A] [Module.Finite K B] (f : G.Hom H)
    (J : FiniteResolution H) (L : FiniteResolution G)
attribute [local instance] FiniteGroup.dualFinite Alternate.Rep.action Alternate.Rep.tower


local notation "α" => Dual.augmentation G
local notation "β" => Dual.augmentation H

namespace Comparison
variable {f J L} (T : Comparison f J L)

def onCochain (z : J.cochains q) : L.cochains q := by
  let e : Ground α →ₗ[K] Ground β := {
    toFun := retag β
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine ⟨(T.map q).comp (z.val.comp e), (Comodule.intertwines_iff _ _ _).mpr ?_⟩
  intro a c
  have he : e ((FiniteGroup.trivial G).action a c) = (FiniteGroup.trivial H).action (f.dual a) (e c) := by
    rw [FiniteGroup.trivial,ofModule_action,FiniteGroup.trivial,ofModule_action]
    change α a * val α c = β (f.dual a) * val α c
    rw [f.dual_aug]
  have h := (Comodule.intertwines_iff _ _ _).mp z.property (f.dual a) (e c)
  simp only [LinearMap.comp_apply,he,← h]
  exact (T.map_smul q a (z.val (e c))).symm

theorem onCochain_apply (z : J.cochains q) (c : K) :
    (T.onCochain z).val (c : Ground α) = T.map q (z.val (c : Ground β)) := rfl

def onCycle (z : J.cocycles q) : L.cocycles q :=
  ⟨T.onCochain z.val,by
    refine LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.ext fun c => ?_))
    change L.d q (T.map q (z.val.val (retag β c))) = 0
    rw [T.chain,J.closed z _,map_zero]⟩

theorem onCycle_apply (z : J.cocycles q) (c : K) :
    (T.onCycle z).val.val (c : Ground α) = T.map q (z.val.val (c : Ground β)) := rfl

theorem total_cycle (z : J.cocycles q) :
    L.model.cyclesEquiv q (L.cyclesEquiv q (T.onCycle z)) =
      T.toComparison.onCycle f.dual_aug (J.model.cyclesEquiv q (J.cyclesEquiv q z)) :=
  Subtype.ext (LinearMap.ext fun c => (T.total_apply q (z.val.val (retag β c))).symm)

end Comparison

variable [CharP K 2]

def toEnd (q : ℕ) : J.Cohomology q →ₗ[K] J.model.Ext :=
  (J.model.grade q).subtype.comp (J.derived q).toLinearMap

theorem toEnd_injective (q : ℕ) : Function.Injective (J.toEnd q) :=
  Subtype.val_injective.comp (J.derived q).injective

theorem toEnd_cls (z : J.cocycles q) :
    J.toEnd q (J.cls q z) =
      J.model.fromHom q (J.model.classOf q (J.model.cyclesEquiv q (J.cyclesEquiv q z))) := rfl

theorem toEnd_product (x : J.Cohomology p) (y : J.Cohomology q) :
    J.toEnd (p+q) (J.product x y) = J.toEnd p x * J.toEnd q y := J.product_derived x y

def pull (q : ℕ) : J.Cohomology q →ₗ[K] L.Cohomology q :=
  (L.derived q).symm.toLinearMap.comp
    (((Alternate.Pullback.derivedMap f J.model L.model).toLinearMap.comp (J.toEnd q)).codRestrict _
      fun x => Alternate.Pullback.derivedMap_grade f J.model L.model (J.derived q x).property)

theorem pull_derived (x : J.Cohomology q) : L.toEnd q (pull f J L q x) =
    Alternate.Pullback.derivedMap f J.model L.model (J.toEnd q x) :=
  congrArg Subtype.val ((L.derived q).apply_symm_apply _)

theorem pull_product (x : J.Cohomology p) (y : J.Cohomology q) :
    pull f J L (p+q) (J.product x y) = L.product (pull f J L p x) (pull f J L q y) := by
  apply L.toEnd_injective
  rw [pull_derived,L.toEnd_product,pull_derived,pull_derived,J.toEnd_product,map_mul]

theorem pull_class (T : Comparison f J L) (z : J.cocycles q) :
    pull f J L q (J.cls q z) = L.cls q (T.onCycle z) := by
  apply L.toEnd_injective
  rw [pull_derived,J.toEnd_cls,L.toEnd_cls,T.total_cycle]
  exact Alternate.Restriction.natural f.dual J.model L.model f.dual_aug T.toComparison _

theorem pull_independent (T U : Comparison f J L) (z : J.cocycles q) :
    L.cls q (T.onCycle z) = L.cls q (U.onCycle z) :=
  (pull_class f J L T z).symm.trans (pull_class f J L U z)

end FiniteResolution

end
end CharTwo.Bar.Yoneda.Rational
