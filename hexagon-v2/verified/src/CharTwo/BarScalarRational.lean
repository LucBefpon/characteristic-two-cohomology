import CharTwo.BarScalarAction

/-!
# Scalar extension of rational conjugation on cohomology

The coactions commute as tensors over the larger field. Equivalently,
for an arbitrary point and any algebra over the larger field the action
on the extended cohomology spectrum restricts to the original action.
-/

namespace CharTwo
noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace Scalar.Extends
variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {i : B →+* C} (h : Extends K L i)

def coactionMap (A : Type) [CommRing A] [Algebra K A] :
    B ⊗[K] A →+* C ⊗[L] (L ⊗[K] A) :=
  (Algebra.TensorProduct.map h.equiv.toAlgHom (AlgHom.id L (L ⊗[K] A))).toRingHom.comp
    (Scalar.tensor K L B A).toRingHom

theorem coactionMap_tmul (b : B) (a : A) :
    h.coactionMap A (b ⊗ₜ[K] a) = i b ⊗ₜ[L] ((1:L) ⊗ₜ[K] a) := by
  change Algebra.TensorProduct.map h.equiv.toAlgHom (AlgHom.id L _) (Scalar.tensor K L B A _) = _
  rw [Scalar.tensor_tmul,Algebra.TensorProduct.map_tmul,AlgEquiv.coe_toAlgHom,h.equiv_one]
  rfl

theorem coactionMap_part (G : AffineGroup K A) (u : L →ₗ[K] K) (v : (G.extendField L).Dual)
    (t : B ⊗[K] A) :
    h.part u (Bar.FiniteGroup.slice v.lin (h.coactionMap A t)) =
      Bar.FiniteGroup.slice (G.lowerDual L u v).lin t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b a =>
    rw [h.coactionMap_tmul,Bar.FiniteGroup.slice_simple,h.part_smul,
      Bar.FiniteGroup.slice_simple,G.lowerDual_apply]

theorem part_separates {x y : C} (he : ∀ u, h.part u x = h.part u y) : x = y := by
  apply h.equiv.symm.injective
  apply CharTwo.slice_ext
  exact he

variable {G : AffineGroup K A} (X : G.AlgebraAction B) (Y : (G.extendField L).AlgebraAction C)

theorem coaction_of_part
    (he : ∀ u v x, h.part u (Y.rep.action v (i x)) = X.rep.action (G.lowerDual L u v) x)
    (x : B) : Y.ρ (i x) = h.coactionMap A (X.ρ x) := by
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  let w := AffineGroup.Dual.ofLin (G.extendField L) v
  apply h.part_separates
  intro u
  exact (he u w x).trans (h.coactionMap_part G u w (X.ρ x)).symm

theorem point_of_coaction
    (he : ∀ x, Y.ρ (i x) = h.coactionMap A (X.ρ x))
    {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : C →ₐ[L] R) (g : (G.extendField L).Point R) :
    h.point (Y.point p g) = X.point (h.point p) (G.restrictPoint L R g) := by
  apply AlgHom.ext
  intro x
  rw [point_apply, Y.point_def, X.point_def,he]
  generalize X.ρ x = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b a =>
    rw [h.coactionMap_tmul,Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul,h.point_apply,G.restrictPoint_eval]

end Scalar.Extends

namespace AffineGroup
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem scalarBarH_coaction (x : G.H) :
    (G.extendField L).cupAction.ρ (G.scalarBarH L x) =
      (G.scalarBarH_extends L).coactionMap A (G.cupAction.ρ x) :=
  (G.scalarBarH_extends L).coaction_of_part _ _ (G.scalarBarH_action L) x

theorem scalarBarH_point {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : (G.extendField L).H →ₐ[L] R) (g : (G.extendField L).Point R) :
    (G.scalarBarH_extends L).point ((G.extendField L).cupAction.point p g) =
      G.cupAction.point ((G.scalarBarH_extends L).point p) (G.restrictPoint L R g) :=
  (G.scalarBarH_extends L).point_of_coaction _ _ (G.scalarBarH_coaction L) p g

theorem scalarH_coaction (s : G.Smooth) (x : G.H) :
    (G.extendField L).cupAction.ρ (G.scalarH L s x) =
      (G.scalarH_extends L s).coactionMap A (G.cupAction.ρ x) := by
  generalize G.scalarH_extends L s = h
  revert h
  rw [G.scalarH_eq_bar]
  exact fun _ => G.scalarBarH_coaction L x

theorem scalarH_point (s : G.Smooth)
    {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : (G.extendField L).H →ₐ[L] R) (g : (G.extendField L).Point R) :
    (G.scalarH_extends L s).point ((G.extendField L).cupAction.point p g) =
      G.cupAction.point ((G.scalarH_extends L s).point p) (G.restrictPoint L R g) :=
  (G.scalarH_extends L s).point_of_coaction _ _ (G.scalarH_coaction L s) p g

end AffineGroup
end
end CharTwo
