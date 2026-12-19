import CharTwo.SymbolBigCell
import CharTwo.SymbolBox

/-!
# Regularity, transposition, and the two-sided coefficient rows

For two-sided height at most the specified weight, the matrix row
on the product of groups is a section in each variable. After the
tensor identification, evaluation at the representative of the
longest element takes inversion to transposition.
-/
namespace CharTwo.AffineGroup.BigCell
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {W : Weights K (G.Point K) Λ} (B : BigCell W)
  (e : A →ₗ[K] K) (i : Λ × Λ) (a : A)

theorem left_regular (y : G.Point K) :
    (fun g => B.decomposition.matrix e i a (g,y)) ∈ G.regular.toLinearMap.range := by
  let u := Dual.ofLin G (e.comp (B.decomposition.proj i))
  refine ⟨u.op (G.regularR y⁻¹ a),funext fun g => ?_⟩
  exact G.op_regular u _ _

theorem right_regular (x : G.Point K) :
    (fun g => B.decomposition.matrix e i a (x,g)) ∈ G.regular.toLinearMap.range :=
  G.right_matrix ((e.comp (B.decomposition.proj i)).comp (G.regularL x⁻¹)) a

theorem matrix_act (p z : G.Point K × G.Point K) :
    B.decomposition.matrix e i (G.biaction p a) z =
      B.decomposition.matrix e i a (p⁻¹*z) := by
  rw [Weights.Split.matrix_apply,Weights.Split.matrix_apply,mul_inv_rev,inv_inv,
    map_mul,mul_apply_eq_comp]

theorem matrix_inv (z : G.Point K × G.Point K) :
    B.decomposition.matrix B.test i (G.σ a) z =
      B.decomposition.matrix B.test i.swap a z.swap := by
  rw [Weights.Split.matrix_apply,Weights.Split.matrix_apply]
  have he : G.biaction z⁻¹ (G.σ a) = G.σ (G.biaction (z.swap)⁻¹ a) :=
    (G.biaction_inv (z.swap)⁻¹ a).symm
  rw [he]
  have hp := bi_proj_inv B.split B.unit i.swap (G.biaction (z.swap)⁻¹ a)
  rw [Prod.swap_swap] at hp
  change B.n.eval _ = B.n.eval _
  rw [← hp,← Point.inv_eval,B.inv]

private theorem pair_inv (x y : G.Point K) : (x,y)⁻¹ = (x⁻¹,y⁻¹) := rfl

theorem left_induced (ha : a ∈ B.decomposition.level (B.weights.ht i)) (y : G.Point K) :
    (fun g => B.decomposition.matrix e i a (g,y)) ∈ G.Induced W i.1 := by
  refine ⟨B.left_regular e i a y,?_,?_⟩
  · intro g u hu
    have he := B.decomposition.matrix_lower (bi_lowers _ _ B.down) e ha (g,y)
      (show (u,1) ∈ B.weights.lower from ⟨hu,B.unit.lower⟩)
    simpa only [pair_inv,Prod.mk_mul_mk,inv_one,mul_one] using he
  · intro g t ht
    have he := B.decomposition.matrix_torus e i a (g,y)
      (show (t,1) ∈ B.weights.torus from ⟨ht,B.unit.torus⟩)
    change B.decomposition.matrix e i a ((g,y)*(t,1)⁻¹) =
      (W.χ i.1 t * W.χ i.2 1) * _ at he
    simpa only [pair_inv,Prod.mk_mul_mk,inv_one,mul_one,B.unit.χ] using he

theorem right_induced (ha : a ∈ B.decomposition.level (B.weights.ht i)) (x : G.Point K) :
    (fun g => B.decomposition.matrix e i a (x,g)) ∈ G.Induced W i.2 := by
  refine ⟨B.right_regular e i a x,?_,?_⟩
  · intro g u hu
    have he := B.decomposition.matrix_lower (bi_lowers _ _ B.down) e ha (x,g)
      (show (1,u) ∈ B.weights.lower from ⟨B.unit.lower,hu⟩)
    simpa only [pair_inv,Prod.mk_mul_mk,inv_one,mul_one] using he
  · intro g t ht
    have he := B.decomposition.matrix_torus e i a (x,g)
      (show (1,t) ∈ B.weights.torus from ⟨B.unit.torus,ht⟩)
    change B.decomposition.matrix e i a ((x,g)*(1,t)⁻¹) =
      (W.χ i.1 1 * W.χ i.2 t) * _ at he
    simpa only [pair_inv,Prod.mk_mul_mk,inv_one,mul_one,B.unit.χ,one_mul] using he

theorem matrix_mem (ha : a ∈ B.decomposition.level (B.weights.ht i)) :
    B.decomposition.matrix e i a ∈ Box (G.Induced W i.1) (G.Induced W i.2) :=
  ⟨B.left_induced e i a ha,B.right_induced e i a ha⟩

theorem matrix_ext
    (h : ∀ u ∈ B.weights.upper, ∀ t ∈ B.weights.torus, ∀ v ∈ B.weights.lower,
      B.decomposition.matrix e i a (u⁻¹*t⁻¹*v⁻¹) = 0) : B.decomposition.matrix e i a = 0 := by
  funext z
  have hr : ∀ g, ∀ u ∈ W.upper, ∀ t ∈ W.torus, ∀ v ∈ W.lower,
      B.decomposition.matrix e i a (g,u⁻¹*t⁻¹*v⁻¹) = 0 := by
    intro g u hu t ht v hv
    have he := B.oppositeCell _ (B.left_regular e i a (u⁻¹*t⁻¹*v⁻¹))
      (fun u' hu' t' ht' v' hv' => h (u',u) ⟨hu',hu⟩ (t',t) ⟨ht',ht⟩ (v',v) ⟨hv',hv⟩)
    exact congrFun he g
  exact congrFun (B.oppositeCell _ (B.right_regular e i a z.1) (hr z.1)) z.2

/-- The highest vector has no other coefficient of equal or higher height. -/
theorem highest_matrix_zero {j : Λ × Λ} (ha : B.weights.Highest G.biaction j a)
    (hne : i ≠ j) (hh : B.weights.ht j ≤ B.weights.ht i) :
    B.decomposition.matrix e i a = 0 := by
  apply B.matrix_ext
  intro u hu t ht v hv
  have hz := bi_lowers B.split B.unit B.down v hv j a ha.1 i hh
  rw [map_sub,sub_eq_zero] at hz
  rw [Weights.Split.matrix_apply,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,inv_inv,
    map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,ha.2 u hu,
    (Weights.mem_eig _ _).mp ha.1 t ht,map_smul,map_smul,hz,
    B.decomposition.proj_other hne ha.1,smul_zero,map_zero]

/-- Opposite-cell density puts a highest vector in its own height stage. -/
theorem highest_level {j : Λ × Λ} (ha : B.weights.Highest G.biaction j a) :
    a ∈ B.decomposition.level (B.weights.ht j) := by
  intro g i hi
  apply B.regular_injective
  rw [map_zero]
  funext z
  have he := congrFun (B.highest_matrix_zero z.eval.toLinearMap i a ha
    (fun h => hi.ne (congrArg B.weights.ht h.symm)) hi.le) g⁻¹
  rw [Weights.Split.matrix_apply,inv_inv] at he
  exact he

end
end CharTwo.AffineGroup.BigCell
