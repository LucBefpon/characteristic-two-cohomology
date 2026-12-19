import CharTwo.BarNerveChain

/-!
# Evaluating the rational coaction itself
The universal formula determines the tensor on a nonreduced parameter
scheme and a nonreduced first kernel.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

/-- Evaluation on a tuple and an independent group parameter. -/
def nerveEval (g : G.Point R) (l : List (G.firstGroup.Point R)) :
    G.FirstCochains ⊗[K] A →ₗ[K] R :=
  (productMap (atList l) g.eval).toLinearMap.comp
    (TensorProduct.map (Bar.Nerve.Regular.project G.firstGroup l.length) LinearMap.id)

theorem nerveEval_tmul (g : G.Point R) (l : List (G.firstGroup.Point R))
    (f : G.FirstCochains) (a : A) :
    G.nerveEval g l (f ⊗ₜ[K] a) = f.eval l * g.eval a := by
  rw [nerveEval, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    Bar.Nerve.Regular.project_eq, AlgHom.toLinearMap_apply, productMap_apply_tmul]
  rfl

theorem nerveEval_slice (u : G.Dual) (l : List (G.firstGroup.Point R))
    (t : G.FirstCochains ⊗[K] A) :
    slice u.lin (G.nerveEval (Point.extend (includeLeft : A →ₐ[K] A ⊗[K] R) G.generic)
      (l.map (Point.extend includeRight)) t) =
      (Bar.FiniteGroup.slice u.lin t).eval l := by
  induction t using TensorProduct.inductionOn with
  | tmul f a =>
    rw [nerveEval_tmul, Bar.Nerve.Regular.eval_natural, Point.extend_eval, generic_eval,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, slice_tmul,
      Bar.FiniteGroup.slice_simple, ← evalLinear_apply _ (_ • f), map_smul, evalLinear_apply]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, ← evalLinear_apply _ (_ + _), map_add,
      evalLinear_apply, evalLinear_apply]

theorem nerveEval_ext {x y : G.FirstCochains ⊗[K] A}
    (h : ∀ {R : Type} [CommRing R] [Algebra K R] (g : G.Point R) (l : List (G.firstGroup.Point R)),
      G.nerveEval g l x = G.nerveEval g l y) : x = y := by
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  apply Bar.Nerve.Regular.eval_ext
  intro S _ _ l
  exact (G.nerveEval_slice (Dual.ofLin G u) l x).symm.trans
    ((congrArg (slice u) (h _ _)).trans (G.nerveEval_slice (Dual.ofLin G u) l y))

/-- The actual coaction evaluates by replacing all arguments simultaneously
by their conjugates under a common parameter. -/
theorem nerveEval_coact (g : G.Point R) (l : List (G.firstGroup.Point R))
    (f : G.FirstCochains) :
    G.nerveEval g l (G.nerveRepresentation.coact f) =
      f.eval (l.map (G.nerveConjugate g)) := by
  rw [nerveEval, LinearMap.comp_apply, ← G.nerveRepresentation_project l.length f,
    Bar.Nerve.Regular.project_eq, AlgHom.toLinearMap_apply]
  change (G.nervePowerAction l.length).point (atList l) g (f.coeff l.length) = _
  rw [nervePowerAction_eval, tuple_atList]

/-- Characterization of the total coaction by the ordinary formula on points. -/
theorem nerveCoact_unique (f : G.FirstCochains) (t : G.FirstCochains ⊗[K] A) :
    t = G.nerveRepresentation.coact f ↔
    ∀ {R : Type} [CommRing R] [Algebra K R] (g : G.Point R) (l : List (G.firstGroup.Point R)),
      G.nerveEval g l t = f.eval (l.map (G.nerveConjugate g)) := by
  constructor
  · rintro rfl
    exact fun g l => G.nerveEval_coact g l f
  · intro h
    exact G.nerveEval_ext (fun g l => (h g l).trans (G.nerveEval_coact g l f).symm)


end
end CharTwo.AffineGroup
