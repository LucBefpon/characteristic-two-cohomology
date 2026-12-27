import PhaseTwo.HeightSize
import PhaseTwo.HeightSplittingField

/-! # Finite stages over the original field -/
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

omit [CharP K 2] in
theorem stage_size {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {i : R →+* S} (h : Scalar.Extends K L i) (P : Submodule K R)
    {Y : (G.extendField L).AlgebraAction (Untwist L S)} (e : d.HeightIso Y)
    (m : ℤ) (he : d.W Y.rep m = Untwist.sub (extendSpace h P)) :
    Module.Finite K P ∧ Module.finrank K P = (d.orderLabels (red.extendField L)).size m := by
  have hu := e.height_size (d.orderLabels (red.extendField L))
    (d.ext_character (red.extendField L)).finite_sections m
  rw [he] at hu
  let := hu.1
  let := ABDimension.finite_of_untwisted (extendSpace h P)
  let f := restrictSpace h P _ rfl
  exact ⟨ABDimension.descend_finite f,
    (ABDimension.finrank_scalar f).trans ((Untwist.finrank _).symm.trans hu.2)⟩

theorem H_size (m : ℤ) :
    Module.Finite K ((H red).space m) ∧
    Module.finrank K ((H red).space m) = (d.orderLabels (red.extendField L)).size m := by
  obtain ⟨e,_⟩ := d.ext_graded (red.extendField L)
  exact stage_size red d (G.scalarExt_extends L) ((H red).space m) e m
    (derived_height_base d red m)

theorem T_size (m : ℤ) :
    Module.Finite K ((T red).space m) ∧
    Module.finrank K ((T red).space m) = (d.orderLabels (red.extendField L)).size m := by
  obtain ⟨e,_⟩ := (d.weights_and_degrees (red.extendField L)).tate.height
  exact stage_size red d (G.scalarT_extends L) ((T red).space m) e m
    (tate_height_base d red m)

theorem B_size (m : ℤ) :
    Module.Finite K ((BarH red).space m) ∧
    Module.finrank K ((BarH red).space m) = (d.orderLabels (red.extendField L)).size m := by
  have h : ((BarH red).space m).map G.barExt.toLinearMap = (H red).space m := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (fun _ hx => bar_forward red m _ hx))
      fun x hx => ⟨G.barExt.symm x,bar_backward red m x hx,G.barExt.apply_symm_apply x⟩
  let f := (Submodule.equivMapOfInjective G.barExt.toLinearMap G.barExt.injective
    ((BarH red).space m)).trans (LinearEquiv.ofEq _ _ h)
  let := (H_size red d m).1
  exact ⟨Module.Finite.equiv f.symm,f.finrank_eq.trans (H_size red d m).2⟩

end
end PhaseTwo.CohomologyHeight
