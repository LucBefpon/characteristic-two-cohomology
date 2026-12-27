import AstraSprint.Curve52

/-!
# The correction identity for a reflection

Comparing the second and fourth coefficients under the opposite root
subgroup replaces the pairwise normalization of Chevalley constants.
This gives an exact square formula, including the degenerate coroot case.
-/

namespace CharTwo.Hexagon.Shift52
noncomputable section
open CharTwo.Lattice CharTwo.Local AffineGroup AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a : F.P} {x y : G.lie}

open _root_.Polynomial in
private theorem coeff24 (v₀ v₁ v₂ w₁ w₂ w₃ w₄ : G.lie)
    (he : ∀ t : K, v₀ + t • v₁ + t^2 • v₂ =
      v₀ + t • w₁ + t^2 • w₂ + t^3 • w₃ + t^4 • w₄) : v₂ = w₂ ∧ w₄ = 0 := by
  have hp (f : G.lie →ₗ[K] K) : C (f v₀) + C (f v₁) * X^1 + C (f v₂) * X^2 =
      C (f v₀) + C (f w₁) * X^1 + C (f w₂) * X^2 + C (f w₃) * X^3 + C (f w₄) * X^4 := by
    apply Polynomial.funext
    intro t
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, pow_one]
    simpa only [map_add, map_smul, smul_eq_mul, mul_comm t, mul_comm (t^2),
      mul_comm (t^3), mul_comm (t^4)] using congrArg f (he t)
  constructor
  · apply G.lieBasis.ext_elem
    intro i
    have e := congrArg (fun p : K[X] => p.coeff 2) (hp (G.lieBasis.coord i))
    simpa [coeff_C, coeff_C_mul_X_pow, Module.Basis.coord_apply] using e
  · apply G.lieBasis.ext_elem
    intro i
    have e := congrArg (fun p : K[X] => p.coeff 4) (hp (G.lieBasis.coord i))
    simpa [coeff_C, coeff_C_mul_X_pow, Module.Basis.coord_apply] using e.symm

omit [Infinite K] in
private theorem expand_rsq (v z u : G.lie) (t : K) :
    G.rsq (v + t • z + t^2 • u) =
      G.rsq v + t • G.model.ad v z + t^2 • (G.rsq z + G.model.ad v u) +
      t^3 • G.model.ad z u + t^4 • G.rsq u := by
  rw [← G.model_rsq, G.model.squareMap_add, G.model.squareMap_add, G.model.squareMap_smul,
    G.model.squareMap_smul, G.model_rsq, G.model_rsq, G.model_rsq,
    map_smul, map_smul, G.model.ad_symm (v + t • z), map_add, map_smul, smul_add, smul_add,
    smul_smul, G.model.ad_symm u v, G.model.ad_symm u z, ← pow_succ, ← pow_mul]
  abel

theorem top_square {r : d.Root a} (hx : Quadratic r x) (hs : Quadratic r (G.rsq x)) :
    top r (G.rsq x) = G.rsq (G.model.ad r.plus.vector x) + G.model.ad x (top r x) ∧
    G.rsq (top r x) = 0 := by
  apply coeff24 (G.rsq x) (G.model.ad r.plus.vector (G.rsq x)) _
    (G.model.ad x (G.model.ad r.plus.vector x)) _
    (G.model.ad (G.model.ad r.plus.vector x) (top r x)) _
  intro t
  rw [← hs t, ← localAd_sq, hx t, expand_rsq]

variable (g : d.DominantRoot a)
include g

/-- Algebraic square formula before division. -/
theorem corrected_square (r : d.Root a) {z : G.lie} (hx : Quadratic r x)
    (hz : Quadratic r z) {u q : K}
    (hs : G.rsq x = z + u • r.corootTangent)
    (hq : G.rsq (G.model.ad r.plus.vector x) = q • r.corootTangent)
    (t : K) : G.rsq (x + t • top r x) =
      z + t • top r z + (u + t*q) • r.corootTangent := by
  have hc := quadratic_weight g r (F.T.tangent_weight_zero r.coroot_mem) (by rw [zero_pair]; decide)
  obtain ⟨ht, hu⟩ := top_square hx (by rw [hs]; exact hz.add (hc.smul u))
  rw [hs, map_add, map_smul, top_coroot g r, smul_zero, add_zero, hq] at ht
  rw [← G.model_rsq, G.model.squareMap_add, G.model.squareMap_smul, G.model_rsq,
    G.model_rsq, map_smul, hu, smul_zero, add_zero, hs, ht, smul_add, smul_smul, add_smul]
  have hzero := twice K ((t * q) • r.corootTangent)
  calc
    _ = z + u • r.corootTangent + t • G.model.ad x (top r x) +
          ((t * q) • r.corootTangent + (t * q) • r.corootTangent) := by rw [hzero, add_zero]
    _ = _ := by abel

end
end CharTwo.Hexagon.Shift52

#print axioms CharTwo.Hexagon.Shift52.top_square
#print axioms CharTwo.Hexagon.Shift52.corrected_square
