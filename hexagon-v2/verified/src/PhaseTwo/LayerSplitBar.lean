import PhaseTwo.LayerSplitScalar
import PhaseTwo.GroundSequenceLevi
import PhaseTwo.GaloisLayerKernel
import PhaseTwo.SplitField

/-! # Equivariant sections for Bar restriction on every degree and height over the original field -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction CharTwo.AstraSprint.Levi
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))

theorem bar_split_chart {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} (d : F.Data)
    {σ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ) (q : ℕ) (m : ℤ) :
    Nonempty (SplitLayers ((bar red.smooth).alongHom ι.frobeniusTwist).rep
      (bar redH.smooth).rep
      (barPart_strict redH ι red hι q (m-1)) (barPart_strict redH ι red hι q m)) := by
  have hf : ((bar red.smooth).alongHom ι.frobeniusTwist).rep.Intertwines
      (bar redH.smooth).rep ι.pullH.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp (bar_over ι redH.smooth red.smooth) v x
  exact of_split redH (G.scalarBarH_extends E)
    (changed_along redH ι (G.scalarBarH_extends E) (bar_factor (G := G) red.smooth)
      (bar_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarBarH_coaction E))
    (barPart_scalar redH ι E q (m-1)) (barPart_scalar redH ι E q m)
    (barJoint_scalar redH ι E q (m-1)) (barJoint_scalar redH ι E q m)
    (barPart_strict redH ι red hι q (m-1)) (barPart_strict redH ι red hι q m)
    ((GaloisLayer.barBasis redH ι red).mono q (by omega)) hf
    (GaloisLayer.bar_stable redH ι red q (m-1)) (GaloisLayer.bar_stable redH ι red q m)
    (GroundSequence.bar_split (redH.extendField E) (ι.scalarExtension E) (red.extendField E)
      d (levi_tower redH red hι E) hs q m)

theorem bar_split (q : ℕ) (m : ℤ) :
    Nonempty (SplitLayers ((bar red.smooth).alongHom ι.frobeniusTwist).rep
      (bar redH.smooth).rep
      (barPart_strict redH ι red hι q (m-1)) (barPart_strict redH ι red hι q m)) := by
  obtain ⟨E,_,_,_,_,ht⟩ := SplitField.split_galois (L := AlgebraicClosure K) redH
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  obtain ⟨d⟩ := (ht.flag (redH.extendField E)).data_exists
    ((redH.extendField E).extendField (AlgebraicClosure K))
  exact bar_split_chart redH ι red hι d (ht.matches (redH.extendField E)) q m

end
end PhaseTwo.LayerSplit
