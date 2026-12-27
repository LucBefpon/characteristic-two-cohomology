import QuotAtlasTranslate
import CharTwo.VertexOrbitRankTangent

/-! The degree exponent can be read at the given mark. The tangent
comparison uses right translation on the group, since the marked
orbit maps are related by precomposition with this translation. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.OrbitRank
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {Y : G.AlgebraAction B}
    {y z : B →ₐ[K] K} {u : G.Point K}

theorem right_counit (u : G.Point K) (a : A) : G.ε (G.rightPull u a) = u.eval a := by
  have h := right_eval u (1 : G.Point K) a
  rw [one_mul] at h
  exact h

theorem right_at (u : G.Point K) (a : A) : u.eval (G.rightPull u⁻¹ a) = G.ε a := by
  rw [right_eval,show base K u⁻¹ = u⁻¹ from rfl,mul_inv_cancel]
  rfl

def tangentRight (u : G.Point K) : G.lie ≃ₗ[K] tangentSpace u.eval where
  toFun v := ⟨v.val.lin.comp (G.rightPull u).toLinearMap,by
    intro x y
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
    rw [v.property,right_counit,right_counit]⟩
  invFun w := ⟨Dual.ofLin G (w.val.comp (G.rightPull u⁻¹).toLinearMap),by
    intro x y
    change w.val (G.rightPull u⁻¹ (x*y)) = G.ε x * w.val (G.rightPull u⁻¹ y) +
      G.ε y * w.val (G.rightPull u⁻¹ x)
    rw [map_mul,w.property,right_at,right_at]⟩
  left_inv v := by
    apply Subtype.ext
    apply Dual.ext
    intro a
    change v.val.lin (G.rightPull u (G.rightPull u⁻¹ a)) = _
    rw [←AlgHom.comp_apply,←G.rightPull_mul,mul_inv_cancel,G.rightPull_one]
    rfl
  right_inv w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change w.val (G.rightPull u⁻¹ (G.rightPull u a)) = _
    rw [←AlgHom.comp_apply,←G.rightPull_mul,inv_mul_cancel,G.rightPull_one]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CharP K 2]

theorem translated_derivative (e : z = y.comp (Y.act u⁻¹)) (v : G.lie) :
    (differential (Y.orbitAt y) u.eval (tangentRight u v)).val = Y.orbitDifferential z v := by
  apply LinearMap.ext
  intro b
  rw [orbitDifferential_inverse,Cartier.tangent_inv,orbitAt_translate e]
  rfl

theorem translated_rank [Algebra.FiniteType K A] (e : z = y.comp (Y.act u⁻¹)) :
    Module.finrank K (Y.orbitDifferential z).range =
      Module.finrank K (Y.orbitDifferential y).range := by
  let := G.finite_lie
  have he : (Y.orbitDifferential z).ker =
      ((differential (Y.orbitAt y) u.eval).comp (tangentRight u).toLinearMap).ker := by
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,←translated_derivative e]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have h := sameRank (K := K) (V := ↥G.lie) (C := Module.Dual K B)
    (W := ↥(tangentSpace (u.eval.comp (Y.orbitAt y)))) he
  have surj : (tangentRight u).toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr
    (tangentRight u).surjective
  rw [LinearMap.range_comp_of_range_eq_top _ surj] at h
  exact h.trans (differential_group Y y u)

#print axioms translated_derivative
#print axioms translated_rank

end
end QuotAtlas
