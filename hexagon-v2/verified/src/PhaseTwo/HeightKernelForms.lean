import PhaseTwo.HeightKernelBigraded

/-! # The bar and Tate presentations of the strict degree and height restriction -/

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
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open _root_.PhaseTwo.CohomologyHeight _root_.PhaseTwo.ABReview
variable (red : G.Reductive) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))


theorem level_iso {X : L.AlgebraAction C} {Y : L.AlgebraAction D}
    (e : C ≃ₐ[K] D) (he : X.rep.Intertwines Y.rep e.toLinearMap) (m : ℤ) :
    ((half (height redL X)).space m).map e.toLinearMap = (half (height redL Y)).space m := by
  rw [half_space,half_space]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact map_height redL he hx
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨x,(reflect_height redL he e.injective).mp hy,rfl⟩

theorem split_part (q : ℕ) (m : ℤ) :
    (extPart redL ι q m).map (splitting red).toLinearMap = tatePart redL ι red q m := by
  have he : G.extAction.rep.Intertwines G.tateAction.rep (splitting red).toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (AlgebraAction.equivariant_action.mp (splitting_spec red).equivariant.forward)
  rw [extPart,tatePart,Submodule.map_inf _ (splitting red).injective,
    level_iso redL (splitting red) (intertwines_along ι he) m]
  rfl

theorem bar_part (q : ℕ) (m : ℤ) :
    (barPart redL ι q m).map G.barExt.toLinearMap = extPart redL ι q m := by
  have he : G.cupAction.rep.Intertwines G.extAction.rep G.barExt.toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (AlgebraAction.equivariant_action.mp G.bar_to_ext)
  rw [barPart,extPart,Submodule.map_inf _ G.barExt.injective,G.barExt_degree,
    level_iso redL G.barExt (intertwines_along ι he) m]

theorem split_target (q : ℕ) (m : ℤ) :
    (L.FirstExtq q ⊓ (H redL).space m).map (splitting redL).toLinearMap =
      tatePiece redL q ⊓ (T redL).space m := by
  have he : L.extAction.rep.Intertwines L.tateAction.rep (splitting redL).toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (AlgebraAction.equivariant_action.mp (splitting_spec redL).equivariant.forward)
  rw [CohomologyHeight.H,CohomologyHeight.T,Submodule.map_inf _ (splitting redL).injective,level_iso redL (splitting redL) he m]
  rfl

theorem bar_target (q : ℕ) (m : ℤ) :
    (L.Hq q ⊓ (BarH redL).space m).map L.barExt.toLinearMap =
      L.FirstExtq q ⊓ (H redL).space m := by
  have he : L.cupAction.rep.Intertwines L.extAction.rep L.barExt.toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (AlgebraAction.equivariant_action.mp L.bar_to_ext)
  rw [BarH,CohomologyHeight.H,Submodule.map_inf _ L.barExt.injective,L.barExt_degree,level_iso redL L.barExt he m]

include red hι

theorem tatePart_strict (q : ℕ) (m : ℤ) :
    (tatePart redL ι red q m).map ι.pullT.toLinearMap = tatePiece redL q ⊓ (T redL).space m := by
  have he : ι.pullT.toLinearMap.comp (splitting red).toLinearMap =
      (splitting redL).toLinearMap.comp ι.pullExt.toLinearMap :=
    LinearMap.ext (_root_.PhaseTwo.splitting_levi redL red ι hι)
  rw [← split_part,← Submodule.map_comp,he,Submodule.map_comp,extPart_strict redL ι red hι,split_target]

theorem barPart_strict (q : ℕ) (m : ℤ) :
    (barPart redL ι q m).map ι.pullH.toLinearMap = L.Hq q ⊓ (BarH redL).space m := by
  have he : L.barExt.toLinearMap.comp ι.pullH.toLinearMap =
      ι.pullExt.toLinearMap.comp G.barExt.toLinearMap :=
    LinearMap.ext fun x => (ι.pullExt_barExt x).symm
  apply Submodule.map_injective_of_injective (f := L.barExt.toLinearMap) L.barExt.injective
  rw [← Submodule.map_comp,he,Submodule.map_comp,bar_part,extPart_strict redL ι red hι,bar_target]


end
end PhaseTwo.HeightKernel
