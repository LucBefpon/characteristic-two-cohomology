import PhaseTwo.OrbitFieldStabilizerCoefficients

/-! # Ground-field tests from a single representative, without choosing a rational partner -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

/-- Read the squares of the adjoint coefficients at the geometric partner directly
on the Lie side. Only the given rational point occurs in this condition. -/
def ConeTest (p : Null G) : Prop :=
  ∀ v : G.lie, G.model.ad p.val v = 0 → ∀ a : A,
    atNull p (SquarePair.forward red (adjCoeff v a)) = (v.val.lin a)^2

/-- Read the squares of the bracket coefficients at the geometric partner directly
on the group side. -/
def GroupTest (q : Invol G) : Prop :=
  ∀ v : G.lie, localAd q.val v = v → ∀ a : A,
    involutionEval q.val q.property (SquarePair.backward red (bracketCoeff v a)) = 0

variable {L : Type} [Field L] [Algebra K L] [CharP L 2]
variable {p : Null G} {q : Invol G} {x : Null (G.extendField L)} {y : Invol (G.extendField L)}

theorem forward_value (hp : Pair (red.extendField L) (extendNull red L p) y)
    (v : G.lie) (a : A) :
    algebraMap K L (atNull p (SquarePair.forward red (adjCoeff v a))) =
      ((localAd y.val (KernelField.vector L v)).val.lin (1 ⊗ₜ[K] a))^2 := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  rw [← adjCoeff_eval,← extendNull_apply red L p]
  exact ((SquarePair.paired_base red L _ _).mp hp).forward_eq _

theorem backward_value (hp : Pair (red.extendField L) x (extendGroup L q))
    (v : G.lie) (a : A) :
    algebraMap K L (involutionEval q.val q.property (SquarePair.backward red (bracketCoeff v a))) =
      (((G.extendField L).model.ad x.val (KernelField.vector L v)).val.lin (1 ⊗ₜ[K] a))^2 := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  rw [← bracketCoeff_eval red,← extendGroup_apply L q]
  exact ((SquarePair.paired_base red L _ _).mp hp).backward_eq _

theorem forward_test (hp : Pair (red.extendField L) (extendNull red L p) y) (v : G.lie) :
    (∀ a : A, atNull p (SquarePair.forward red (adjCoeff v a)) = (v.val.lin a)^2) ↔
      localAd y.val (KernelField.vector L v) = KernelField.vector L v := by
  constructor
  · intro h
    apply vector_ext
    intro a
    apply SquarePair.sq_injective L
    rw [← forward_value red hp, h,map_pow,vector_eval]
  intro h a
  apply (algebraMap K L).injective
  rw [forward_value red hp,h,vector_eval,map_pow]

theorem backward_test (hp : Pair (red.extendField L) x (extendGroup L q)) (v : G.lie) :
    (∀ a : A, involutionEval q.val q.property (SquarePair.backward red (bracketCoeff v a)) = 0) ↔
      (G.extendField L).model.ad x.val (KernelField.vector L v) = 0 := by
  constructor
  · intro h
    apply vector_ext
    intro a
    apply SquarePair.sq_injective L
    rw [← backward_value red hp,h,map_zero]
    exact (zero_pow (show 2 ≠ (0:ℕ) by decide)).symm
  intro h a
  apply (algebraMap K L).injective
  rw [backward_value red hp,h,map_zero]
  exact zero_pow (show 2 ≠ (0:ℕ) by decide)

end
end PhaseTwo.OrbitFieldStabilizer
