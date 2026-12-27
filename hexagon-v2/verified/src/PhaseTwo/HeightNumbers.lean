import PhaseTwo.HeightCartanField
import PhaseTwo.HeightStageSize
import PhaseTwo.HeightRowsField

/-! # Finite dimensions in the two gradings over the given field -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
  {F : (G.extendField L).Flag} (red : G.Reductive) (d : F.Data)

structure Counts {R : Type} [CommRing R] [Algebra K R]
    (red : G.Reductive) (d : F.Data) (J : Increasing K R)
    (P : ℕ → Submodule K J.Gr) : Prop where
  stage : ∀ m, Module.Finite K (J.space m) ∧
    Module.finrank K (J.space m) = (d.orderLabels (red.extendField L)).size m
  row : ∀ m, Module.Finite K (J.grade m) ∧ Module.finrank K (J.grade m) =
    ∑ i ∈ (d.orderLabels (red.extendField L)).row m, Module.finrank L (d.nabla i.val)
  joint : ∀ m q, Module.Finite K ↥(J.grade m ⊓ P q) ∧ Module.finrank K ↥(J.grade m ⊓ P q) =
    ∑ i ∈ (d.orderLabels (red.extendField L)).jointRow m q, Module.finrank L (d.nabla i.val)

omit [CharP K 2] in
theorem counts_of {R : Type} [CommRing R] [Algebra K R]
    (J : Increasing K R) (P : ℕ → Submodule K J.Gr)
    (Z : G.AlgebraAction J.Gr)
    (u : Presentation (red.extendField L).smooth d (action L Z)
      (fun m => (J.grade m).baseChange L) (fun q => (P q).baseChange L))
    (h : ∀ m, Module.Finite K (J.space m) ∧
      Module.finrank K (J.space m) = (d.orderLabels (red.extendField L)).size m) :
    Counts red d J P :=
  ⟨h,row_size (K := K) (R := J.Gr) (G := G.extendField L) (d := d)
    (X := action L Z) (J := J.grade) (P := P) (red.extendField L) u,
    joint_size (K := K) (R := J.Gr) (G := G.extendField L) (d := d)
      (X := action L Z) (J := J.grade) (P := P) (red.extendField L) u⟩

theorem ext_counts : Counts red d (H red) (Hdegree red) := by
  obtain ⟨t⟩ := triple_exists (red.extendField L) d
  exact counts_of red d (H red) (Hdegree red) (extActions red).gr
    (extForm red d t) (H_size red d)

theorem tate_counts : Counts red d (T red) (Tdegree red) := by
  obtain ⟨t⟩ := triple_exists (red.extendField L) d
  exact counts_of red d (T red) (Tdegree red) (tateActions red).gr
    (tateForm red d t) (T_size red d)

theorem bar_counts : Counts red d (BarH red) (Bdegree red) := by
  obtain ⟨t⟩ := triple_exists (red.extendField L) d
  exact counts_of red d (BarH red) (Bdegree red) (barActions red).gr
    (barForm red d t) (B_size red d)

theorem counts :
    Counts red d (H red) (Hdegree red) ∧ Counts red d (T red) (Tdegree red) ∧
    Counts red d (BarH red) (Bdegree red) :=
  ⟨ext_counts red d,tate_counts red d,bar_counts red d⟩

end
end PhaseTwo.CohomologyHeight
