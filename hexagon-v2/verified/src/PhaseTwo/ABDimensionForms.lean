import PhaseTwo.ABDimensionDegree
import PhaseTwo.ABReviewTate

/-! # Actual graded pieces of the bar and Tate forms -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {E : Type} [Field E] [Algebra K E]


open ABReview

def barEquiv (G : AffineGroup K A) (q : ℕ) : G.Hq q ≃ₗ[K] G.FirstExtq q :=
  (Submodule.equivMapOfInjective G.barExt.toLinearMap G.barExt.injective (G.Hq q)).trans
    (LinearEquiv.ofEq _ _ (G.barExt_degree q))

def tateEquiv (red : G.Reductive) (q : ℕ) : G.FirstExtq q ≃ₗ[K] tatePiece red q :=
  Submodule.equivMapOfInjective (splitting red).toLinearMap (splitting red).injective _

theorem bar_finite (red : G.Reductive) (q : ℕ) : Module.Finite K (G.Hq q) := by
  let := finite_degree red q
  exact Module.Finite.equiv (barEquiv G q).symm

theorem tate_finite (red : G.Reductive) (q : ℕ) : Module.Finite K (tatePiece red q) := by
  let := finite_degree red q
  exact Module.Finite.equiv (tateEquiv red q)

def extend_bar (G : AffineGroup K A) (E : Type) [Field E] [Algebra K E] [CharP E 2] (q : ℕ) :
    E ⊗[K] (G.Hq q) ≃ₗ[E] (G.extendField E).Hq q :=
  restrict_base (G.extendBarH E).toLinearEquiv _ _ (G.extendBarH_degree E q)

theorem extend_bar_tmul [CharP E 2] {q : ℕ} (c : E) (x : G.Hq q) :
    (extend_bar G E q (c ⊗ₜ[K] x)).val = c • G.scalarBarH E x.val :=
  G.extendBarH_tmul E c x.val

def extend_tate (red : G.Reductive) (E : Type) [Field E] [Algebra K E] [CharP E 2] (q : ℕ) :
    E ⊗[K] (tatePiece red q) ≃ₗ[E] tatePiece (red.extendField E) q :=
  (LinearEquiv.baseChange K E _ _ (tateEquiv red q).symm).trans
    ((extend_degree G E q).trans (tateEquiv (red.extendField E) q))

theorem extend_tate_tmul [CharP E 2] (red : G.Reductive) {q : ℕ} (c : E) (x : tatePiece red q) :
    (extend_tate red E q (c ⊗ₜ[K] x)).val = c • G.scalarT E x.val := by
  obtain ⟨y,rfl⟩ := (tateEquiv red q).surjective x
  let t := tateEquiv red q
  let s := splitting (red.extendField E)
  let p : G.FirstExtq q → _ := fun z => s (extend_degree G E q (c ⊗ₜ[K] z)).val
  exact (congrArg p (t.symm_apply_apply y)).trans
    ((congrArg s (extend_degree_tmul c y)).trans ((map_smul s c _).trans
      (congrArg (c • ·) (splitting_scalar red E y.val))))

end
end PhaseTwo.ABDimension
