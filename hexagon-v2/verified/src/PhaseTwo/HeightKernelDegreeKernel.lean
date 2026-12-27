import PhaseTwo.HeightKernelAmbient
import PhaseTwo.HeightKernelDegreeLevi

/-! # The degree kernel inside the ambient untwisted representation -/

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

abbrev extDegreeKernel (q : ℕ) :=
  piece G q ⊓ LinearMap.ker (Untwist.extend ι.pullExt).toLinearMap

abbrev tateDegreeKernel (q : ℕ) :=
  tatePiece red q ⊓ LinearMap.ker (Untwist.extend ι.pullT).toLinearMap

omit [CharP K 2] [IsAlgClosed K] in
theorem finite_intersection {M : Type} [AddCommGroup M] [Module K M] {P Q : Submodule K M}
    (h : Module.Finite K P) : Module.Finite K ↥(P ⊓ Q) :=
  Module.Finite.of_injective (Submodule.inclusion (show P ⊓ Q ≤ P from inf_le_left))
    (Submodule.inclusion_injective _)

include hι

theorem ext_kernel_finiteGood (q : ℕ) :
    FiniteGood d ((G.extUntwist red.smooth).alongHom ι).rep (extDegreeKernel ι q)
      (L.separating_of_smooth redL.smooth) := by
  let := finite_piece red q
  have hk : Module.Finite K (extDegreeKernel ι q) :=
    Module.Finite.of_injective (Submodule.inclusion (show extDegreeKernel ι q ≤ piece G q from inf_le_left))
      (Submodule.inclusion_injective _)
  obtain ⟨J,_⟩ := (theoremB_levi_rational redL red ι hι d).1.kernel
  have r := retracts_kernel (p := (Untwist.extend ι.pullExt).toLinearMap) (e' := projector L q)
    (retract_along (retract_ext red q) ι) (pull_projector ι q)
  exact r.finiteGood redL J

include redL in
theorem ext_kernel_count (q : ℕ) (μ : F.P) :
    multiplicity d ((G.extUntwist red.smooth).alongHom ι).rep (extDegreeKernel ι q) μ =
      kernelCount ι red d q μ := by
  obtain ⟨a,ha⟩ := ext_degree redL ι red hι d q
  have h := ambient_count (p := (Untwist.extend ι.pullExt).toLinearMap) a (fun x => rfl) μ
  exact h.symm.trans (ha μ).1

theorem tate_kernel_finiteGood (q : ℕ) :
    FiniteGood d ((G.tateUntwist red.smooth).alongHom ι).rep (tateDegreeKernel ι red q)
      (L.separating_of_smooth redL.smooth) := by
  have hk : Module.Finite K (tateDegreeKernel ι red q) :=
    finite_intersection (finite_tatePiece red q)
  obtain ⟨J,_⟩ := (theoremB_levi_rational redL red ι hι d).2.kernel
  have r := retracts_kernel (p := (Untwist.extend ι.pullT).toLinearMap) (e' := tateProjector redL q)
    (retract_along (retract_tate red q) ι) (pull_tateProjector redL red ι hι q)
  exact r.finiteGood redL J

include redL in
theorem tate_kernel_count (q : ℕ) (μ : F.P) :
    multiplicity d ((G.tateUntwist red.smooth).alongHom ι).rep (tateDegreeKernel ι red q) μ =
      kernelCount ι red d q μ := by
  obtain ⟨a,ha⟩ := tate_degree redL ι red hι d q
  have h := ambient_count (p := (Untwist.extend ι.pullT).toLinearMap) a (fun x => rfl) μ
  exact h.symm.trans (ha μ).1


end
end PhaseTwo.HeightKernel
