import CharTwo.RankField
import CharTwo.RankOrbitMinor
import CharTwo.BarJacobsonExtend

/-!
# Rank of Lie derivatives over a function field

For an algebra with a dense orbit of rational points, the span of
the infinitesimal action over the function field has the rank of
the orbit map at the identity. No separability assumption is used.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open Rank
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} (Y : G.AlgebraAction R) (y : R →ₐ[K] K)

open Jacobson

def operatorsOnRing (i : G.lie) : R →+ R := (Y.rep.action i.val).toAddMonoidHom

theorem operatorsOnRing_leibniz (i : G.lie) : Leibniz (Y.operatorsOnRing i) := Y.lie_product i

variable [CharP K 2]

theorem operatorsOnRing_square (i : G.lie) :
    (Y.operatorsOnRing i).comp (Y.operatorsOnRing i) ∈ operators Y.operatorsOnRing := by
  apply Submodule.subset_span
  refine ⟨⟨i.val*i.val,lie_square i.property⟩,?_⟩
  apply AddMonoidHom.ext
  intro x
  change Y.rep.action (i.val*i.val) x = _
  rw [map_mul]
  rfl

theorem operatorsOnRing_bracket (i j : G.lie) :
    (Y.operatorsOnRing i).comp (Y.operatorsOnRing j) +
    (Y.operatorsOnRing j).comp (Y.operatorsOnRing i) ∈ operators Y.operatorsOnRing := by
  apply Submodule.subset_span
  refine ⟨⟨_,lie_bracket i.property j.property⟩,?_⟩
  apply AddMonoidHom.ext
  intro x
  change Y.rep.action (i.val*j.val+j.val*i.val) x = _
  rw [map_add,map_mul,map_mul]
  rfl

variable [IsDomain R] [CharP R 2] (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]

abbrev fieldOperators (Y : G.AlgebraAction R) :=
  extended L Y.operatorsOnRing Y.operatorsOnRing_leibniz

omit [CharP K 2] in
theorem fieldOperators_scales (i : G.lie) :
    Scales (Y.operatorsOnRing i) (Y.fieldOperators L i) :=
  extended_scales L _ _ i

def fieldLinear [Algebra K L] [IsScalarTower K R L] : G.lie →ₗ[K] (L →+ L) where
  toFun := Y.fieldOperators L
  map_add' i j := by
    apply DFunLike.coe_injective
    apply (Y.fieldOperators_scales L (i+j)).unique
    have eq : Y.operatorsOnRing (i+j) = Y.operatorsOnRing i + Y.operatorsOnRing j := by
      apply AddMonoidHom.ext
      intro x
      change Y.rep.action (i.val+j.val) x = _
      rw [map_add]
      rfl
    rw [eq]
    exact (Y.fieldOperators_scales L i).add (Y.fieldOperators_scales L j)
  map_smul' c i := by
    apply DFunLike.coe_injective
    apply (Y.fieldOperators_scales L (c • i)).unique
    have eq : Y.operatorsOnRing (c • i) = algebraMap K R c • Y.operatorsOnRing i := by
      apply AddMonoidHom.ext
      intro x
      change Y.rep.action (c • i.val) x = algebraMap K R c * Y.rep.action i.val x
      rw [map_smul,LinearMap.smul_apply,Algebra.smul_def]
    rw [eq]
    have hs := (Y.fieldOperators_scales L i).smul (algebraMap K R c)
    rw [← IsScalarTower.algebraMap_apply K R L,algebraMap_smul L c (Y.fieldOperators L i)] at hs
    exact hs

variable [Algebra.FiniteType K A]

theorem fieldOperators_finite : Module.Finite L (operators (Y.fieldOperators L)) := by
  let := G.finite_lie
  let : Algebra K L := ((algebraMap R L).comp (algebraMap K R)).toAlgebra
  let : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Rank.finite_span_range (Y.fieldLinear L)

theorem fieldOperators_rank
    (dense : ∀ a, (∀ g : G.Point K, g.eval (Y.orbitAt y a) = 0) → a = 0) :
    Module.finrank L (operators (Y.fieldOperators L)) =
      Module.finrank K (LinearMap.range (Y.orbitDifferential y)) := by
  let := Y.fieldOperators_finite L
  have eq := Y.generic_minor_iff y (algebraMap R L) (IsFractionRing.injective R L) dense
  apply Nat.le_antisymm
  · apply Y.orbit_minor_le y
    exact (eq _).mp (field_minor (Y.fieldOperators L) (Y.fieldOperators_scales L))
  · apply field_minor_le (Y.fieldOperators L) (Y.fieldOperators_scales L)
    exact (eq _).mpr (Y.orbit_minor y)

end
end CharTwo.AffineGroup.AlgebraAction

#print axioms CharTwo.AffineGroup.AlgebraAction.fieldOperators_rank
