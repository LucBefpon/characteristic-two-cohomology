import PhaseTwo.GroundFiltrationKernels

/-! # Split Levi restriction kernels over the original field, in each degree -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open HeightField HeightKernel UpperField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
variable [IsAlgClosed L] {F : (H.extendField L).Flag} (d : F.Data)
    {σ : (splitTorus K F.rank).Hom H.frobeniusTwist}
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (hs : Matches F σ)
include hι hs


theorem ext_kernel (q : ℕ) :
    Refined d ((derived red.smooth).alongHom ι.frobeniusTwist).rep
      (extKernel ι q) (extJoint redH ι q)
      (kernelCount (ι.scalarExtension L) (red.extendField L) d q) := by
  have u := levi_geometric redH red hι L
  have hf := ext_kernel_finiteGood (redH.extendField L) (ι.scalarExtension L)
    (red.extendField L) u d q
  have hc := ext_kernel_count (redH.extendField L) (ι.scalarExtension L)
    (red.extendField L) u d q
  refine along_descent (extGeo red L) redH ι hs hf hc
    (extKernel_base ι L q) ?_
  intro m
  rw [show extendSpace (extGeo red L).scalar (extJoint redH ι q m) = _ from
    extJoint_scalar redH ι L q m]
  exact ext_joint_closed _ _ (red.extendField L) d q m


theorem bar_kernel (q : ℕ) :
    Refined d ((bar red.smooth).alongHom ι.frobeniusTwist).rep
      (barKernel ι q) (barJoint redH ι q)
      (kernelCount (ι.scalarExtension L) (red.extendField L) d q) := by
  have u := levi_geometric redH red hι L
  have hf := bar_kernel_finiteGood (redH.extendField L) (ι.scalarExtension L)
    (red.extendField L) u d q
  have hc := bar_kernel_count (redH.extendField L) (ι.scalarExtension L)
    (red.extendField L) u d q
  refine along_descent (barGeo red L) redH ι hs hf hc
    (barKernel_base ι L q) ?_
  intro m
  rw [show extendSpace (barGeo red L).scalar (barJoint redH ι q m) = _ from
    barJoint_scalar redH ι L q m]
  exact bar_joint_closed _ _ (red.extendField L) d q m


theorem tate_kernel (q : ℕ) :
    Refined d ((tate red.smooth).alongHom ι.frobeniusTwist).rep
      (tateKernel ι red q) (tateJoint redH ι red q)
      (kernelCount (ι.scalarExtension L) (red.extendField L) d q) := by
  have u := levi_geometric redH red hι L
  have hf := tate_kernel_finiteGood (redH.extendField L) (ι.scalarExtension L)
    (red.extendField L) u d q
  have hc := tate_kernel_count (redH.extendField L) (ι.scalarExtension L)
    (red.extendField L) u d q
  refine along_descent (tateGeo red L) redH ι hs hf hc
    (tateKernel_base ι red L q) ?_
  intro m
  rw [show extendSpace (tateGeo red L).scalar (tateJoint redH ι red q m) = _ from
    tateJoint_scalar redH ι L red q m]
  exact tate_joint_closed _ _ (red.extendField L) d q m

end
end PhaseTwo.GroundFiltration
