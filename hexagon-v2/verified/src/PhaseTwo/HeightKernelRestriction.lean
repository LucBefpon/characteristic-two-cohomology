import PhaseTwo.HeightKernelExact
import PhaseTwo.HeightKernelField

/-! # Height-exact Levi restriction, rationally and after all test algebra extensions -/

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
variable (red : G.Reductive) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))

omit [Algebra.FiniteType K B] in
theorem restriction_layers {U : L.AlgebraAction C} {Y : L.AlgebraAction D}
    {f : C →ₐ[K] D} (hf : U.Equivariant Y f) (m : ℤ)
    (hs : ∀ n : ℤ, ((half (height redL U)).space n).map f.toLinearMap =
      (half (height redL Y)).space n) :
    Nonempty (ExactLayers U.rep Y.rep (hs (m-1)) (hs m)) :=
  exact_layers _ _ ((half (height redL U)).mono (show m-1 ≤ m by omega))
    ((Bar.FiniteGroup.intertwines_all _ _ _).mpr (AlgebraAction.equivariant_action.mp hf))
    (height_stable redL U _) (height_stable redL U _)

theorem ext_exact (m : ℤ) :
    Nonempty (ExactLayers (G.extAction.alongHom ι).rep L.extAction.rep
      (strict_field redL ι red hι (m-1)).1 (strict_field redL ι red hι m).1) := by
  have hf : (G.extAction.alongHom ι).Equivariant L.extAction ι.pullExt :=
    AlgebraAction.equivariant_action.mpr fun u x => by
      rw [AlgebraAction.alongHom_action]
      exact AlgebraAction.over_action.mp ι.ext_over u x
  exact restriction_layers redL hf m fun n => (strict_field redL ι red hι n).1

theorem tate_exact (m : ℤ) :
    Nonempty (ExactLayers (G.tateAction.alongHom ι).rep L.tateAction.rep
      (strict_field redL ι red hι (m-1)).2 (strict_field redL ι red hι m).2) := by
  have hf : (G.tateAction.alongHom ι).Equivariant L.tateAction ι.pullT :=
    AlgebraAction.equivariant_action.mpr fun u x => by
      rw [AlgebraAction.alongHom_action]
      exact AlgebraAction.over_action.mp ι.tate_over u x
  exact restriction_layers redL hf m fun n => (strict_field redL ι red hι n).2



end
end PhaseTwo.HeightKernel
