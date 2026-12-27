import CharTwo.BarAdjointMatrix

/-!
# The cup action is conjugation on normalized bar cohomology

For every test algebra, point, and linear functional on its coefficients,
we compute the action on a cocycle by putting the adjoint matrix of the
point in each of its input slots. The comparison is a coaction identity
and does not rely on density of ground-field points.
-/

namespace CharTwo.AffineGroup
noncomputable section
open Bar.Relative
variable {K A β R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    [Fintype β] (b : Module.Basis β K G.Aug)

def barActionCycle (u : G.Dual) (z : Bar.cycles K G.Aug) : Bar.cycles K G.Aug :=
  ⟨_, pull_cycle b (G.barMatrix b) (G.barMatrix_preserves b) u.lin z⟩

theorem cupClass_diagonal (z : Bar.cycles K G.Aug) :
    G.cupClass (Bar.diagonalCycles G.model.v G.polyD G.model.squareCompatible z) =
      Bar.cls K G.Aug z :=
  G.comparison.symm_apply_apply (Bar.cls K G.Aug z)

/-- All coefficient slices of the action, computed on the bar resolution. -/
theorem cup_action_bar (u : G.Dual) (z : Bar.cycles K G.Aug) :
    G.cupAction.rep.action u (Bar.cls K G.Aug z) = Bar.cls K G.Aug (G.barActionCycle b u z) := by
  rw [← G.cupClass_diagonal z, G.cup_action_cls, ← G.cupClass_diagonal]
  apply congrArg G.cupClass
  apply Subtype.ext
  rw [G.cycle_action_val]
  exact (diagonal_pull b _ _ _ (G.barMatrix_diagonal b) u.lin z.val).symm

variable [CommRing R] [Algebra K R] (g : G.Point R)

/-- Specialize the universal matrix to the chosen test point. -/
def barTestMatrix : G.Aug →ₗ[K] β → R where
  toFun x i := g.eval (G.barMatrix b x i)
  map_add' x y := by funext i; rw [map_add, Pi.add_apply, map_add]; rfl
  map_smul' c x := by funext i; rw [map_smul, Pi.smul_apply, map_smul]; rfl

omit [Fintype β] in
theorem barTestMatrix_apply (x : G.Aug) (i : β) :
    G.barTestMatrix b g x i = g.eval (G.barMatrix b x i) := rfl

/-- The matrix represents the actual conjugated distribution, on all
regular functions. -/
theorem barTestMatrix_expansion (x : G.Aug) (a : A) :
    G.adj g ((Algebra.ofId K R).toLinearMap.comp (G.barLin x)) a =
      ∑ j, G.barTestMatrix b g x j * algebraMap K R (G.barLin (b j) a) := by
  have he : g.eval.toLinearMap.comp (G.barAdj x) =
      G.adj g ((Algebra.ofId K R).toLinearMap.comp (G.barLin x)) := by
    rw [G.barAdj_eq, G.adj_extend, extend_generic]
    refine congrArg (G.adj g) (LinearMap.ext fun c => ?_)
    exact g.eval.commutes _
  rw [← he, LinearMap.comp_apply, AlgHom.toLinearMap_apply, G.barMatrix_expand b, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, g.eval.commutes, barTestMatrix_apply]

theorem barTestMatrix_preserves : PreservesProduct b (G.barTestMatrix b g) := by
  intro x y j
  simp only [barTestMatrix_apply, G.barMatrix_preserves b x y j, map_sum, map_mul, AlgHom.commutes]

theorem barTest_value (l : List G.Aug) (f : Bar.Cochain K G.Aug) :
    value b (G.barTestMatrix b g) l f = g.eval (value b (G.barMatrix b) l f) := by
  induction l generalizing f with
  | nil => rw [value_nil, value_nil, g.eval.commutes]
  | cons x l ih =>
    rw [value_cons, value_cons, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [ih, map_mul, barTestMatrix_apply]

/-- Apply the test point to every input and a linear functional to the
resulting R-valued cochain. -/
def barTestCycle (u : R →ₗ[K] K) (z : Bar.cycles K G.Aug) : Bar.cycles K G.Aug :=
  ⟨_, pull_cycle b (G.barTestMatrix b g) (G.barTestMatrix_preserves b g) u z⟩

theorem barTestCycle_val (u : R →ₗ[K] K) (z : Bar.cycles K G.Aug) (l : List G.Aug) :
    (G.barTestCycle b g u z).val l = u (value b (G.barTestMatrix b g) l z.val) := rfl

/-- Scheme-theoretic conjugation on the normalized bar complex induces
exactly the rational cup action used in Theorem A. -/
theorem cup_action_bar_test (u : R →ₗ[K] K) (z : Bar.cycles K G.Aug) :
    G.cupAction.rep.action (Dual.ofLin G (u.comp g.eval.toLinearMap)) (Bar.cls K G.Aug z) =
      Bar.cls K G.Aug (G.barTestCycle b g u z) := by
  rw [G.cup_action_bar b]
  apply congrArg (Bar.cls K G.Aug)
  apply Subtype.ext
  apply Bar.Cochain.ext
  intro l
  rw [barTestCycle_val, barTest_value]
  rfl

end
end CharTwo.AffineGroup
