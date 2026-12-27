import PhaseTwo.HeightKernelJointClosed
import PhaseTwo.HeightKernelAscent

/-! # Arbitrary-field intersections with pure good layers over every geometric extension -/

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

theorem ext_joint_good (q : ℕ) (m : ℤ) :
    GoodAt (redL.extendField E) b
      (((G.extendField E).extUntwist (red.extendField E).smooth).alongHom
        (ι.scalarExtension E)).rep
      (Untwist.sub (extendSpace (G.scalarExt_extends E) (extJoint redL ι q (m-1))))
      (Untwist.sub (extendSpace (G.scalarExt_extends E) (extJoint redL ι q m))) m := by
  obtain ⟨J,_⟩ := ext_kernel_finiteGood (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) (levi_geometric redL red hι E) b q
  rw [extJoint_scalar,extJoint_scalar,
    ext_joint_closed _ _ (red.extendField E) b,ext_joint_closed _ _ (red.extendField E) b]
  exact at_level (redL.extendField E) J m rfl rfl

theorem bar_joint_good (q : ℕ) (m : ℤ) :
    GoodAt (redL.extendField E) b
      (((G.extendField E).cupUntwist (red.extendField E).smooth).alongHom
        (ι.scalarExtension E)).rep
      (Untwist.sub (extendSpace (G.scalarBarH_extends E) (barJoint redL ι q (m-1))))
      (Untwist.sub (extendSpace (G.scalarBarH_extends E) (barJoint redL ι q m))) m := by
  obtain ⟨J,_⟩ := bar_kernel_finiteGood (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) (levi_geometric redL red hι E) b q
  rw [barJoint_scalar,barJoint_scalar,
    bar_joint_closed _ _ (red.extendField E) b,bar_joint_closed _ _ (red.extendField E) b]
  exact at_level (redL.extendField E) J m rfl rfl

theorem tate_joint_good (q : ℕ) (m : ℤ) :
    GoodAt (redL.extendField E) b
      (((G.extendField E).tateUntwist (red.extendField E).smooth).alongHom
        (ι.scalarExtension E)).rep
      (Untwist.sub (extendSpace (G.scalarT_extends E) (tateJoint redL ι red q (m-1))))
      (Untwist.sub (extendSpace (G.scalarT_extends E) (tateJoint redL ι red q m))) m := by
  obtain ⟨J,_⟩ := tate_kernel_finiteGood (redL.extendField E) (ι.scalarExtension E)
    (red.extendField E) (levi_geometric redL red hι E) b q
  rw [tateJoint_scalar,tateJoint_scalar,
    tate_joint_closed _ _ (red.extendField E) b,tate_joint_closed _ _ (red.extendField E) b]
  exact at_level (redL.extendField E) J m rfl rfl



end
end PhaseTwo.HeightKernel
