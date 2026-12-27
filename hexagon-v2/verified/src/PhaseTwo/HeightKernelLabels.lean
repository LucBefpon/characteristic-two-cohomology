import PhaseTwo.HeightKernelCounted

/-! # Degreewise multiplicities in every geometric stage and layer -/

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

theorem ext_joint_labels (q : ℕ) (m : ℤ) :
    CountedAt (redL.extendField E) b
      (((G.extendField E).extUntwist (red.extendField E).smooth).alongHom
        (ι.scalarExtension E)).rep
      (Untwist.sub (extendSpace (G.scalarExt_extends E) (extJoint redL ι q (m-1))))
      (Untwist.sub (extendSpace (G.scalarExt_extends E) (extJoint redL ι q m))) m
      (kernelCount (ι.scalarExtension E) (red.extendField E) b q) := by
  have u := levi_geometric redL red hι E
  have hf := ext_kernel_finiteGood (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  have hc := ext_kernel_count (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  rw [extJoint_scalar,extJoint_scalar]
  exact counted_at (redL.extendField E)
    (ext_joint_closed _ _ (red.extendField E) b q (m-1))
    (ext_joint_closed _ _ (red.extendField E) b q m) hc hf

theorem bar_joint_labels (q : ℕ) (m : ℤ) :
    CountedAt (redL.extendField E) b
      (((G.extendField E).cupUntwist (red.extendField E).smooth).alongHom
        (ι.scalarExtension E)).rep
      (Untwist.sub (extendSpace (G.scalarBarH_extends E) (barJoint redL ι q (m-1))))
      (Untwist.sub (extendSpace (G.scalarBarH_extends E) (barJoint redL ι q m))) m
      (kernelCount (ι.scalarExtension E) (red.extendField E) b q) := by
  have u := levi_geometric redL red hι E
  have hf := bar_kernel_finiteGood (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  have hc := bar_kernel_count (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  rw [barJoint_scalar,barJoint_scalar]
  exact counted_at (redL.extendField E)
    (bar_joint_closed _ _ (red.extendField E) b q (m-1))
    (bar_joint_closed _ _ (red.extendField E) b q m) hc hf

theorem tate_joint_labels (q : ℕ) (m : ℤ) :
    CountedAt (redL.extendField E) b
      (((G.extendField E).tateUntwist (red.extendField E).smooth).alongHom
        (ι.scalarExtension E)).rep
      (Untwist.sub (extendSpace (G.scalarT_extends E) (tateJoint redL ι red q (m-1))))
      (Untwist.sub (extendSpace (G.scalarT_extends E) (tateJoint redL ι red q m))) m
      (kernelCount (ι.scalarExtension E) (red.extendField E) b q) := by
  have u := levi_geometric redL red hι E
  have hf := tate_kernel_finiteGood (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  have hc := tate_kernel_count (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) u b q
  rw [tateJoint_scalar,tateJoint_scalar]
  exact counted_at (redL.extendField E)
    (tate_joint_closed _ _ (red.extendField E) b q (m-1))
    (tate_joint_closed _ _ (red.extendField E) b q m) hc hf


end
end PhaseTwo.HeightKernel
