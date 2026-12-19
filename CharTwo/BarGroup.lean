import CharTwo.BarExtDegree
import CharTwo.PolynomialComparison

/-!
# Specialization to the distribution algebra of a first Frobenius kernel

The normalized bar quotient used in the manuscript statements is
identified here with the graded ring of derived endomorphisms of the
trivial module over the dual Hopf algebra of the first kernel.
-/

namespace CharTwo.AffineGroup
noncomputable section
open Bar.Resolution MvPolynomial
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A)

local instance distFinite : Module.Finite K G.Dist := G.finite_dist

/-- The first-kernel Ext algebra via a resolution by injective modules. -/
abbrev FirstExt := Ext G.aug

/-- Homogeneous components in the resolution grading. -/
abbrev FirstExtq := extDegree G.aug

/-- The bar cohomology algebra appearing in the assertion is the
derived composition algebra of the trivial distribution module. -/
def barExt : G.H ≃ₐ[K] G.FirstExt := extEquiv G.aug

theorem barExt_degree (q : ℕ) :
    (G.Hq q).map G.barExt.toLinearMap = G.FirstExtq q := extEquiv_degree G.aug q

/-- The comparison from the injective-resolution Ext ring to the
polynomial DGA, including its multiplication. -/
def extComparison : G.FirstExt ≃ₐ[K] G.polyD.H := G.barExt.symm.trans G.comparison

theorem extComparison_degree (q : ℕ) :
    (G.FirstExtq q).map G.extComparison.toLinearMap =
      G.polyD.piece (homogeneousSubmodule G.Index K q) := by
  rw [← G.barExt_degree, ← G.comparison_degree]
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, congrArg G.comparison (G.barExt.symm_apply_apply x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨G.barExt x, ⟨x, hx, rfl⟩, congrArg G.comparison (G.barExt.symm_apply_apply x)⟩

theorem extComparison_cls (f : Bar.cycles K G.Aug) :
    G.extComparison (homotopyClass G.aug (liftCycles G.aug f)) =
      G.polyD.cls (Bar.diagonalCycles G.model.v G.polyD G.model.squareCompatible f) := by
  change G.extComparison (G.barExt (Bar.cls K G.Aug f)) = _
  rw [extComparison, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, G.comparison_cls]

/-- Evaluation of a homogeneous representative means putting the
corresponding primitive distribution in every slot. -/
theorem diagonal_at_tangent (x : G.lie) {q : ℕ} {f : Bar.Cochain K G.Aug}
    (hf : f ∈ Bar.piece K G.Aug q) :
    G.model.atVector x (Bar.diagonal G.model.v f) =
      f (List.replicate q (G.generator x)) := by
  have he := Bar.eval_diagonal G.model.v hf (G.model.basis.repr x)
  rw [G.model.expand] at he
  exact he

end
end CharTwo.AffineGroup
