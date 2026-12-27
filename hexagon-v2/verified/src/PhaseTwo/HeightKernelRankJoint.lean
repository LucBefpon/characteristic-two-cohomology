import PhaseTwo.HeightKernelRankField

/-! # Dimension formulas in each cohomological degree and each Levi height -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open CharTwo.AstraSprint.Levi
open scoped TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redL : L.Reductive) (ι : L.Hom G)
    {E : Type} [Field E] [Algebra K E] [CharP E 2]
open CharTwo.ExtensionA204.OrbitAndOrdinary LeviCheck _root_.PhaseTwo.ABDegree
variable [IsAlgClosed E] {P : (L.extendField E).Flag} (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (b : P.Data)

include hι

theorem ext_joint_counts (q : ℕ) :
    Counts b (kernelCount (ι.scalarExtension E) (red.extendField E) b q)
      (extJoint redL ι q) := by
  have u := levi_geometric redL red hι E
  have hf := ext_kernel_finiteGood (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  have hc := ext_kernel_count (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  refine counts_of_finiteGood (redL.extendField E) (G.scalarExt_extends E) ?_ ?_ hc hf
  · exact fun _ _ h => inf_le_inf_left _ (inf_le_inf_left _
      ((half (height redL (G.extAction.alongHom ι))).mono h))
  intro m
  rw [extJoint_scalar]
  exact ext_joint_closed _ _ (red.extendField E) b q m

theorem bar_joint_counts (q : ℕ) :
    Counts b (kernelCount (ι.scalarExtension E) (red.extendField E) b q)
      (barJoint redL ι q) := by
  have u := levi_geometric redL red hι E
  have hf := bar_kernel_finiteGood (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  have hc := bar_kernel_count (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  refine counts_of_finiteGood (redL.extendField E) (G.scalarBarH_extends E) ?_ ?_ hc hf
  · exact fun _ _ h => inf_le_inf_left _ (inf_le_inf_left _
      ((half (height redL (G.cupAction.alongHom ι))).mono h))
  intro m
  rw [barJoint_scalar]
  exact bar_joint_closed _ _ (red.extendField E) b q m

theorem tate_joint_counts (q : ℕ) :
    Counts b (kernelCount (ι.scalarExtension E) (red.extendField E) b q)
      (tateJoint redL ι red q) := by
  have u := levi_geometric redL red hι E
  have hf := tate_kernel_finiteGood (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  have hc := tate_kernel_count (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  refine counts_of_finiteGood (redL.extendField E) (G.scalarT_extends E) ?_ ?_ hc hf
  · exact fun _ _ h => inf_le_inf_left _ (inf_le_inf_left _
      ((half (height redL (G.tateAction.alongHom ι))).mono h))
  intro m
  rw [tateJoint_scalar]
  exact tate_joint_closed _ _ (red.extendField E) b q m


end
end PhaseTwo.HeightKernel
