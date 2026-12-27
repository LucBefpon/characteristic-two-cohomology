import CharTwo.VertexOrbitRankSpec
import CharTwo.LocalPointGroup

/-!
# Literal differentials at every point of the source

The affine tangent space consists of linear maps into the residue field
satisfying the Leibniz law at the point. Left translation identifies every
source tangent space with its Lie algebra. These identifications commute
with restriction along arbitrary group scheme morphisms.
-/
namespace CharTwo.AffineGroup.OrbitRank
noncomputable section
set_option autoImplicit false
open Module
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : AffineGroup K B}

def tangentSpace (p : R →ₐ[K] K) : Submodule K (Module.Dual K R) where
  carrier := {v | ∀ x z, v (x*z) = p x * v z + p z * v x}
  zero_mem' := by intro x z; simp
  add_mem' := by
    intro v w hv hw x z
    rw [LinearMap.add_apply,hv,hw,LinearMap.add_apply,LinearMap.add_apply,mul_add,mul_add]
    abel
  smul_mem' := by
    intro c v hv x z
    rw [LinearMap.smul_apply,hv,LinearMap.smul_apply,LinearMap.smul_apply]
    simp only [smul_eq_mul]
    ring

def differential (f : R →ₐ[K] A) (p : A →ₐ[K] K) :
    tangentSpace p →ₗ[K] tangentSpace (p.comp f) where
  toFun v := ⟨v.val.comp f.toLinearMap,fun x z => by
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,AlgHom.comp_apply]
    exact v.property _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem differential_apply (f : R →ₐ[K] A) (p : A →ₐ[K] K) (v : tangentSpace p) (x : R) :
    (differential f p v).val x = v.val (f x) := rfl

theorem left_counit (g : G.Point K) (x : A) : G.ε (Arc.leftPull g⁻¹ x) = g.eval x := by
  rw [←G.regular_one,←G.regularL_apply,G.regular_left,inv_inv,mul_one]
  rfl

theorem left_at (g : G.Point K) (x : A) : g.eval (Arc.leftPull g x) = G.ε x := by
  rw [←G.regular_apply,←G.regularL_apply,G.regular_left,inv_mul_cancel,G.regular_one]

def tangentTranslate (g : G.Point K) : G.lie ≃ₗ[K] tangentSpace g.eval where
  toFun v := ⟨v.val.lin.comp (Arc.leftPull g⁻¹).toLinearMap,fun x z => by
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
    rw [v.property,left_counit,left_counit]⟩
  invFun v := ⟨Dual.ofLin G (v.val.comp (Arc.leftPull g).toLinearMap),fun x z => by
    change v.val (Arc.leftPull g (x*z)) = G.ε x * v.val (Arc.leftPull g z) +
      G.ε z * v.val (Arc.leftPull g x)
    rw [map_mul,v.property,left_at,left_at]⟩
  left_inv v := by
    apply Subtype.ext
    apply Dual.ext
    intro x
    change v.val.lin (Arc.leftPull g⁻¹ (Arc.leftPull g x)) = _
    rw [←AlgHom.comp_apply,←Arc.leftPull_mul,inv_mul_cancel,Arc.leftPull_one]
    rfl
  right_inv v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change v.val (Arc.leftPull g (Arc.leftPull g⁻¹ x)) = _
    rw [←AlgHom.comp_apply,←Arc.leftPull_mul,mul_inv_cancel,Arc.leftPull_one]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_left (f : H.Hom G) (g : H.Point K) (a : A) :
    Arc.leftPull g (f.pull a) = f.pull (Arc.leftPull (f.point g) a) := by
  change (f.point ((base B g)⁻¹ * H.generic)).eval a =
    (Point.extend f.pull ((base A (f.point g))⁻¹ * G.generic)).eval a
  rw [map_mul,map_inv,map_mul,map_inv,extend_base]
  rfl

variable [CharP K 2] (Y : G.AlgebraAction R) (y : R →ₐ[K] K)

theorem differential_orbit (f : H.Hom G) (g : H.Point K) (v : H.lie) (x : R) :
    (differential (f.pull.comp (Y.orbitAt y)) g.eval (tangentTranslate g v)).val x =
      Y.orbitDifferential y (f.tangent v) (Y.act (f.point g⁻¹) x) := by
  change v.val.lin (Arc.leftPull g⁻¹ (f.pull (Y.orbitAt y x))) = _
  rw [pull_left,AlgebraAction.orbitDifferential_inverse,Cartier.tangent_inv,Hom.tangent_apply,
    Y.orbitAt_act]
  rfl

theorem differential_kernel (f : H.Hom G) (g : H.Point K) :
    ((differential (f.pull.comp (Y.orbitAt y)) g.eval).comp (tangentTranslate g).toLinearMap).ker =
      ((Y.orbitDifferential y).comp f.tangent).ker := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.comp_apply]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    let a := f.point g⁻¹
    have he : Y.act a (Y.act a⁻¹ x) = x := by
      rw [←AlgHom.comp_apply,←Y.act_mul,mul_inv_cancel,Y.act_one]
      rfl
    have hh := differential_orbit Y y f g v (Y.act a⁻¹ x)
    change differential _ _ (tangentTranslate g v) = 0 at h
    rw [h,he] at hh
    exact hh.symm
  intro h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (differential _ _ (tangentTranslate g v)).val x = _
  rw [differential_orbit,h]
  rfl

theorem differential_rank [Algebra.FiniteType K B] (f : H.Hom G) (g : H.Point K) :
    finrank K (differential (f.pull.comp (Y.orbitAt y)) g.eval).range =
      finrank K ((Y.orbitDifferential y).comp f.tangent).range := by
  let := H.finite_lie
  have h := sameRank (K := K) (V := ↥H.lie)
    (C := ↥(tangentSpace (g.eval.comp (f.pull.comp (Y.orbitAt y)))))
    (W := Module.Dual K R) (differential_kernel Y y f g)
  have hs : (tangentTranslate g).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (tangentTranslate g).surjective
  rwa [LinearMap.range_comp_of_range_eq_top _ hs] at h

theorem differential_group [Algebra.FiniteType K A] (g : G.Point K) :
    finrank K (differential (Y.orbitAt y) g.eval).range =
      finrank K (Y.orbitDifferential y).range := by
  have h := differential_rank Y y (Hom.id G) g
  have he : (Hom.id G).tangent = LinearMap.id := by
    apply LinearMap.ext
    intro v
    rfl
  rw [he,LinearMap.comp_id] at h
  exact h

theorem differential_subgroup [Algebra.FiniteType K A] (J : Subgroup (G.Point K))
    (g : (Hull.scheme J).Point K) :
    finrank K (differential ((Hull.π J).comp (Y.orbitAt y)) g.eval).range =
      finrank K ((Y.orbitDifferential y).domRestrict (subgroupLie J)).range := by
  rw [LinearMap.range_domRestrict,←Hull.tangent,←LinearMap.range_comp]
  exact differential_rank Y y (Hull.incl J) g

end
end CharTwo.AffineGroup.OrbitRank
