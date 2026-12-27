import PhaseTwo.HeightKernelForms

/-! # Degreewise rational short exact sequences in stages and quotients on all test algebras -/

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

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem stable_iso {X : L.AlgebraAction C} {Y : L.AlgebraAction D} (e : C ≃ₐ[K] D)
    (he : X.rep.Intertwines Y.rep e.toLinearMap) (P : Submodule K C) :
    Y.rep.CoeffStable (P.map e.toLinearMap) ↔ X.rep.CoeffStable P := by
  have h := (Bar.FiniteGroup.intertwines_all _ _ _).mp he
  constructor
  · intro hs u x hx
    obtain ⟨y,hy,hye⟩ := hs u _ ⟨x,hx,rfl⟩
    rw [h] at hye
    exact e.injective hye ▸ hy
  rintro hs u _ ⟨x,hx,rfl⟩
  exact ⟨_,hs u _ hx,(h u x).symm⟩

theorem tatePart_stable (q : ℕ) (m : ℤ) :
    (G.tateAction.alongHom ι).rep.CoeffStable (tatePart redL ι red q m) := by
  have he : G.extAction.rep.Intertwines G.tateAction.rep (splitting red).toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr
      (AlgebraAction.equivariant_action.mp (splitting_spec red).equivariant.forward)
  rw [← split_part,stable_iso (splitting red) (intertwines_along ι he)]
  exact extPart_stable redL ι red q m

include red in
theorem barPart_stable (q : ℕ) (m : ℤ) :
    (G.cupAction.alongHom ι).rep.CoeffStable (barPart redL ι q m) := by
  have he : G.cupAction.rep.Intertwines G.extAction.rep G.barExt.toLinearMap :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (AlgebraAction.equivariant_action.mp G.bar_to_ext)
  rw [← stable_iso G.barExt (intertwines_along ι he),bar_part]
  exact extPart_stable redL ι red q m

include red hι

theorem extJoint_exact (q : ℕ) (m : ℤ) :
    Nonempty (ExactLayers (G.extAction.alongHom ι).rep L.extAction.rep
      (extPart_strict redL ι red hι q (m-1)) (extPart_strict redL ι red hι q m)) := by
  have hf : (G.extAction.alongHom ι).rep.Intertwines L.extAction.rep ι.pullExt.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp ι.ext_over u x
  have hi : extPart redL ι q (m-1) ≤ extPart redL ι q m :=
    inf_le_inf_left _ ((half (height redL (G.extAction.alongHom ι))).mono (by omega))
  exact exact_layers _ _ hi hf (extPart_stable redL ι red q _) (extPart_stable redL ι red q _)

theorem barJoint_exact (q : ℕ) (m : ℤ) :
    Nonempty (ExactLayers (G.cupAction.alongHom ι).rep L.cupAction.rep
      (barPart_strict redL ι red hι q (m-1)) (barPart_strict redL ι red hι q m)) := by
  have hf : (G.cupAction.alongHom ι).rep.Intertwines L.cupAction.rep ι.pullH.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp ι.cup_over u x
  have hi : barPart redL ι q (m-1) ≤ barPart redL ι q m :=
    inf_le_inf_left _ ((half (height redL (G.cupAction.alongHom ι))).mono (by omega))
  exact exact_layers _ _ hi hf (barPart_stable redL ι red q _) (barPart_stable redL ι red q _)

theorem tateJoint_exact (q : ℕ) (m : ℤ) :
    Nonempty (ExactLayers (G.tateAction.alongHom ι).rep L.tateAction.rep
      (tatePart_strict redL ι red hι q (m-1)) (tatePart_strict redL ι red hι q m)) := by
  have hf : (G.tateAction.alongHom ι).rep.Intertwines L.tateAction.rep ι.pullT.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp ι.tate_over u x
  have hi : tatePart redL ι red q (m-1) ≤ tatePart redL ι red q m :=
    inf_le_inf_left _ ((half (height redL (G.tateAction.alongHom ι))).mono (by omega))
  exact exact_layers _ _ hi hf (tatePart_stable redL ι red q _) (tatePart_stable redL ι red q _)



end
end PhaseTwo.HeightKernel
