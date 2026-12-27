import PhaseTwo.HeightKernelRings
import PhaseTwo.HeightKernelClosed

/-! # Height-strict Levi restriction over arbitrary fields of characteristic two -/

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


theorem ext_strict_iff (E : Type) [Field E] [Algebra K E] [CharP E 2] (m : ℤ) :
    ((half (height redL (G.extAction.alongHom ι))).space m).map ι.pullExt.toLinearMap =
      (half (height redL L.extAction)).space m ↔
    ((half (height (redL.extendField E)
      ((G.extendField E).extAction.alongHom (ι.scalarExtension E)))).space m).map
        (ι.scalarExtension E).pullExt.toLinearMap =
      (half (height (redL.extendField E) (L.extendField E).extAction)).space m :=
  strict_iff (U := G.extAction.alongHom ι)
    (W := (G.extendField E).extAction.alongHom (ι.scalarExtension E))
    (G.scalarExt_extends E) (L.scalarExt_extends E) (ι.scalarExt_natural E)
    (along_scalar _ (G.scalarExt_coaction E) ι) (L.scalarExt_coaction E) redL m

omit [Algebra.FiniteType K B] in
theorem tate_strict_iff (E : Type) [Field E] [Algebra K E] [CharP E 2] (m : ℤ) :
    ((half (height redL (G.tateAction.alongHom ι))).space m).map ι.pullT.toLinearMap =
      (half (height redL L.tateAction)).space m ↔
    ((half (height (redL.extendField E)
      ((G.extendField E).tateAction.alongHom (ι.scalarExtension E)))).space m).map
        (ι.scalarExtension E).pullT.toLinearMap =
      (half (height (redL.extendField E) (L.extendField E).tateAction)).space m :=
  strict_iff (U := G.tateAction.alongHom ι)
    (W := (G.extendField E).tateAction.alongHom (ι.scalarExtension E))
    (G.scalarT_extends E) (L.scalarT_extends E) (BarFunctor.pullT_scalar ι E)
    (along_scalar _ (G.scalarT_coaction E) ι) (L.scalarT_coaction E) redL m

theorem strict_field (red : G.Reductive) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (m : ℤ) :
    ((half (height redL (G.extAction.alongHom ι))).space m).map ι.pullExt.toLinearMap =
      (half (height redL L.extAction)).space m ∧
    ((half (height redL (G.tateAction.alongHom ι))).space m).map ι.pullT.toLinearMap =
      (half (height redL L.tateAction)).space m := by
  let E := AlgebraicClosure K
  obtain ⟨J⟩ := flag_existence E _ (redL.extendField E)
  obtain ⟨b⟩ := J.data_exists (redL.extendField E)
  exact ⟨(ext_strict_iff redL ι E m).mpr
    (closed_ext (redL.extendField E) (red.extendField E) _ hι b m),
    (tate_strict_iff redL ι E m).mpr
    (closed_tate (redL.extendField E) (red.extendField E) _ hι b m)⟩


end
end PhaseTwo.HeightKernel
