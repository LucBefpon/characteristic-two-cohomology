import PhaseTwo.OrbitFieldStabilizerMatrixComparison

/-! # Intrinsic numerical criteria over the ground field -/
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
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {p : Null G} {q : Invol G}

/-- The rank of the forward test on any basis of the infinitesimal stabilizer. -/
def coneNumber (p : Null G) : ℕ :=
  letI := G.finite_lie
  (coneMatrix red p (Module.finBasis K _)).rank

/-- The rank of the backward test on any basis of the infinitesimal stabilizer. -/
def groupNumber (q : Invol G) : ℕ :=
  letI := G.finite_lie
  (groupMatrix red q (Module.finBasis K _)).rank

theorem cone_number (p : Null G) (b : Basis ι K (G.model.ad p.val).ker) :
    coneNumber red p = (coneMatrix red p b).rank := by
  let := G.finite_lie
  let L := AlgebraicClosure K
  let x := extendNull red L p
  have hp : Pair (red.extendField L) x (expPoint (red.extendField L) x) := SquarePair.exponential _ _
  exact Nat.add_right_cancel ((cone_defect red hp (Module.finBasis K _)).trans (cone_defect red hp b).symm)

theorem group_number (q : Invol G) (c : Basis κ K (diffOp q.val).ker) :
    groupNumber red q = (groupMatrix red q c).rank := by
  let := G.finite_lie
  let L := AlgebraicClosure K
  let y := extendGroup L q
  have hp : Pair (red.extendField L) (psiPoint (red.extendField L) y) y := SquarePair.logarithm _ _
  exact Nat.add_right_cancel ((group_defect red hp (Module.finBasis K _)).trans (group_defect red hp c).symm)

theorem cone_number_zero (p : Null G) : coneNumber red p = 0 ↔ ConeTest red p := by
  let := G.finite_lie
  exact matrix_zero red p (Module.finBasis K _)

theorem group_number_zero (q : Invol G) : groupNumber red q = 0 ↔ GroupTest red q := by
  let := G.finite_lie
  exact group_zero red q (Module.finBasis K _)

theorem matched_number (h : Match red p q) : coneNumber red p = groupNumber red q := by
  let := G.finite_lie
  exact matrix_compare red h (Module.finBasis K _) (Module.finBasis K _)

variable {L : Type} [Field L] [Algebra K L] [CharP L 2]
theorem forward_number {y : Invol (G.extendField L)}
    (hp : Pair (red.extendField L) (extendNull red L p) y) :
    coneNumber red p + finrank L (commonKernel (extendNull red L p) y) =
      finrank K (G.model.ad p.val).ker := by
  let := G.finite_lie
  exact cone_defect red hp (Module.finBasis K _)

theorem backward_number {x : Null (G.extendField L)}
    (hp : Pair (red.extendField L) x (extendGroup L q)) :
    groupNumber red q + finrank L (commonKernel x (extendGroup L q)) =
      finrank K (diffOp q.val).ker := by
  let := G.finite_lie
  exact group_defect red hp (Module.finBasis K _)

theorem transports_full {g : (G.extendField L).Point L} [IsAlgClosed L]
    (hg : g⁻¹ * (expPoint (red.extendField L) (extendNull red L p)).val * g = extendPoint L q.val) :
    coneNumber red p = 0 ↔
      Carries g ((LieStab red p).ideal.map (Scalar.incl K L A))
        ((GroupStab red q).ideal.map (Scalar.incl K L A)) := by
  have hp : Pair (red.extendField L) (extendNull red L p)
      (expPoint (red.extendField L) (extendNull red L p)) := SquarePair.exponential _ _
  exact (cone_number_zero red p).trans (cone_carries red hp hg)

end
end PhaseTwo.OrbitFieldStabilizer
