import CharTwo.TateAction

/-!
# Frobenius factorization of the actual Tate action

The infinitesimal change of every fixed representative is a transfer,
before restriction to the involution scheme. This proves the vanishing on
the quotient independently of detection and the structure of the orbits.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
open Frontier.Tate (fixedRing)
open CharTwo.Symbol
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

theorem conjugation_transfer (v : G.lie) (a : fixedRing G.σ.toRingHom) :
    ∃ b, b + G.σ b = G.conjugation.rep.action v.val a.val := by
  let x := G.leftPoint (AlgHom.id K A)
  let g := G.input A
  let t := AlgebraAction.tensorMap A G.σ
  have tx : Point.extend t x = x⁻¹ := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change Algebra.TensorProduct.map G.σ (AlgHom.id K A) (b ⊗ₜ[K] (1 : A)) =
      G.σ b ⊗ₜ[K] (1 : A)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have tg : Point.extend t g = g := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change Algebra.TensorProduct.map G.σ (AlgHom.id K A) ((1 : A) ⊗ₜ[K] b) =
      (1 : A) ⊗ₜ[K] b
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have he : t ((x * g).eval a.val) = (g⁻¹ * x).eval a.val := by
    change (Point.extend t (x*g)).eval a.val = _
    rw [map_mul, tx, tg, ← show (g⁻¹ * x)⁻¹ = x⁻¹ * g by rw [mul_inv_rev, inv_inv],
      Point.inv_eval, show G.σ a.val = a.val from a.property]
  have ht : Point.extend (G.atOne A) (g⁻¹ * x) = G.generic := by
    rw [map_mul, map_inv, show Point.extend (G.atOne A) g = 1 from G.atOne_input, inv_one, one_mul]
    exact G.atOne_left _
  have h' : (G.slope v).comp (x*g).eval.toLinearMap =
      G.conv G.generic.eval.toLinearMap ((G.slope v).comp g.eval.toLinearMap) := by
    rw [slope_point, show Point.extend (G.atOne A) x = G.generic from G.atOne_left _,
      show (G.slope v).comp x.eval.toLinearMap = 0 from G.slope_left _ _, conv_zero_left, add_zero]
  refine ⟨G.slope v ((x*g).eval a.val), ?_⟩
  change _ = ((G.slope v).comp (g⁻¹ * x * g).eval.toLinearMap) a.val
  rw [slope_point, ht, show Point.extend (G.atOne A) g = 1 from G.atOne_input,
      conv_one, ← h', LinearMap.add_apply]
  apply congrArg (_ + ·)
  exact (AlgebraAction.slice_tensorMap v.val.lin G.σ ((x*g).eval a.val)).symm.trans
    (congrArg (G.slope v) he)

theorem tate_deriv_zero (v : G.lie) (b : G.T) : G.tateAction.deriv v b = 0 := by
  obtain ⟨a, rfl⟩ := cls_surjective _ b
  change G.tateAction.rep.action v.val _ = 0
  rw [tate_action_cls, cls_eq_zero_iff, fixed_action_val]
  exact G.conjugation_transfer v a

variable [CharP K 2] [Algebra.FiniteType K A]

theorem tate_first_fixed (b : G.T) : Representation.FirstFixed G.tateAction.rep b :=
  (Representation.fixed_iff_lie _ _).mpr (fun v => G.tate_deriv_zero v b)

/-- The Tate conjugation representation factors through relative Frobenius. -/
theorem tate_factors (s : G.Smooth) : Representation.FactorsFrobenius G.tateAction.rep :=
  (Representation.factors_iff_first _ s).mpr G.tate_first_fixed

end
end CharTwo.AffineGroup
