import PhaseTwo.HeightKernelJoint
import PhaseTwo.HeightKernelDegreeBar

/-! # Geometric interpretations of degree and height intersections -/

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
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
variable [IsAlgClosed K] (red : G.Reductive) (hι : IsLevi ι) (d : F.Data)

omit [Algebra.FiniteType K B] in
theorem joint_closed (U : L.AlgebraAction C) (Z : L.AlgebraAction (Untwist K C))
    (p : C →ₐ[K] D) (P : Submodule K C) (m : ℤ)
    (h : d.W Z.rep m = Untwist.sub ((half (height redL U)).space m)) :
    Untwist.sub (LinearMap.ker p.toLinearMap ⊓ (P ⊓ (half (height redL U)).space m)) =
      (Untwist.sub P ⊓ LinearMap.ker (Untwist.extend p).toLinearMap) ⊓ d.W Z.rep m := by
  rw [h]
  apply Submodule.ext
  intro x
  change (_ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _)
  exact ⟨fun a => ⟨⟨a.2.1,a.1⟩,a.2.2⟩,fun a => ⟨a.1.2,a.1.1,a.2⟩⟩

theorem ext_joint_closed (q : ℕ) (m : ℤ) :
    Untwist.sub (extJoint redL ι q m) =
      extDegreeKernel ι q ⊓ d.W ((G.extUntwist red.smooth).alongHom ι).rep m := by
  have he := joint_closed redL d (G.extAction.alongHom ι)
    ((G.extUntwist red.smooth).alongHom ι) ι.pullExt (G.FirstExtq q) m
    (height_along redL red.smooth ι ((G.extAction.frobenius_factor_iff red.smooth).mpr (G.extAction_frobenius red.smooth)) d m)
  exact he.trans (Submodule.ext fun x => Iff.rfl)

theorem bar_joint_closed (q : ℕ) (m : ℤ) :
    Untwist.sub (barJoint redL ι q m) =
      barDegreeKernel ι q ⊓ d.W ((G.cupUntwist red.smooth).alongHom ι).rep m := by
  have he := joint_closed redL d (G.cupAction.alongHom ι)
    ((G.cupUntwist red.smooth).alongHom ι) ι.pullH (G.Hq q) m
    (height_along redL red.smooth ι (G.cup_factors red.smooth) d m)
  exact he.trans (Submodule.ext fun x => Iff.rfl)

theorem tate_joint_closed (q : ℕ) (m : ℤ) :
    Untwist.sub (tateJoint redL ι red q m) =
      tateDegreeKernel ι red q ⊓ d.W ((G.tateUntwist red.smooth).alongHom ι).rep m := by
  have he := joint_closed redL d (G.tateAction.alongHom ι)
    ((G.tateUntwist red.smooth).alongHom ι) ι.pullT (ABReview.tatePiece red q) m
    (height_along redL red.smooth ι (G.tate_factors red.smooth) d m)
  exact he.trans (Submodule.ext fun x => Iff.rfl)



end
end PhaseTwo.HeightKernel
