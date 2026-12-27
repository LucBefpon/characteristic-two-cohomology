import CharTwo.ActionMaps

/-! # Constructing algebraic group actions from coefficient operators -/
namespace CharTwo
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [AddCommGroup M] [Module K M]

namespace Bar.FiniteGroup

/-- Coefficient separation holds even if the group has positive dimension. -/
theorem slice_ext_right {s t : M ⊗[K] A} (h : ∀ u : A →ₗ[K] K, slice u s = slice u t) :
    s = t := by
  have e (u : A →ₗ[K] K) (x : M ⊗[K] A) :
      CharTwo.slice u (TensorProduct.comm K M A x) = slice u x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [TensorProduct.comm_tmul, CharTwo.slice_tmul, slice_simple]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  apply (TensorProduct.comm K M A).injective
  apply CharTwo.slice_ext
  intro u
  rw [e, e, h]

theorem intertwines_all {G : AffineGroup K A} {N : Type} [AddCommGroup N] [Module K N]
    (X : Comodule G M) (Y : Comodule G N) (T : M →ₗ[K] N) :
    X.Intertwines Y T ↔ ∀ (u : G.Dual) m, Y.action u (T m) = T (X.action u m) := by
  constructor
  · intro h u m
    rw [Comodule.action_apply, Comodule.action_apply, h, slice_map]
  · intro h m
    apply slice_ext_right
    intro u
    rw [slice_map]
    exact h (AffineGroup.Dual.ofLin G u) m

end Bar.FiniteGroup

namespace AffineGroup.AlgebraAction
open Bar.FiniteGroup
variable (G : AffineGroup K A) (ρ : B →ₐ[K] B ⊗[K] A)

def operator (u : G.Dual) : Module.End K B :=
  (Bar.FiniteGroup.slice u.lin).comp ρ.toLinearMap

variable (h₁ : ∀ b, operator G ρ 1 b = b)
  (hm : ∀ u v b, operator G ρ (u*v) b = operator G ρ u (operator G ρ v b))

include hm in
theorem coassoc_of_operator (b : B) :
    TensorProduct.map ρ.toLinearMap LinearMap.id (ρ b) =
      (TensorProduct.assoc K B A A).symm (TensorProduct.map LinearMap.id G.Δ.toLinearMap (ρ b)) := by
  apply slice_ext_right
  intro v
  apply slice_ext_right
  intro u
  rw [Bar.FiniteGroup.slice_map]
  exact (hm (Dual.ofLin G u) (Dual.ofLin G v) b).symm.trans
    (slice_coproduct G (Dual.ofLin G u) (Dual.ofLin G v) _).symm

include h₁ hm in
def ofOperator : G.AlgebraAction B where
  ρ := ρ
  one p := by
    apply AlgHom.ext
    intro b
    change productMap p (1 : G.Point _).eval (ρ b) = _
    conv_rhs => rw [← h₁ b]
    change _ = p (Bar.FiniteGroup.slice G.ε.toLinearMap (ρ b))
    generalize ρ b = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
    | tmul c a =>
      rw [productMap_apply_tmul, Point.one_eval, Bar.FiniteGroup.slice_simple,
        map_smul, Algebra.smul_def, mul_comm]
      rfl
  mul p g h := by
    apply AlgHom.ext
    intro b
    let L := productMap (productMap p g.eval) h.eval
    have hv := congrArg L (coassoc_of_operator G ρ hm b)
    change productMap p (g*h).eval (ρ b) = productMap (actValue ρ p g) h.eval (ρ b)
    refine Eq.trans ?_ (hv.symm.trans ?_)
    · generalize ρ b = t
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c a =>
        rw [productMap_apply_tmul, Point.mul_eval, TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply, LinearMap.id_apply]
        generalize G.Δ a = s
        induction s using TensorProduct.inductionOn with
        | add x y hx hy =>
          rw [map_add, mul_add, hx, hy, TensorProduct.tmul_add, map_add, map_add]
        | tmul a d =>
          rw [productMap_apply_tmul, TensorProduct.assoc_symm_tmul]
          exact (mul_assoc _ _ _).symm.trans (by simp only [L, productMap_apply_tmul])
    · generalize ρ b = t
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c a =>
        simp only [L, TensorProduct.map_tmul, productMap_apply_tmul]
        rfl

end AffineGroup.AlgebraAction
end
end CharTwo
