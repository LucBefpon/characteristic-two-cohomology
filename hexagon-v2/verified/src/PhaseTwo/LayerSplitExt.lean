import PhaseTwo.LayerSplitScalar
import PhaseTwo.GroundSequenceLevi
import PhaseTwo.GaloisLayerKernel
import PhaseTwo.SplitField

/-! # Equivariant sections for Ext restriction on every degree and height over the original field -/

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

theorem ext_split_chart {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} (d : F.Data)
    {σ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ) (q : ℕ) (m : ℤ) :
    Nonempty (SplitLayers ((derived red.smooth).alongHom ι.frobeniusTwist).rep
      (derived redH.smooth).rep
      (extPart_strict redH ι red hι q (m-1)) (extPart_strict redH ι red hι q m)) := by
  have hf : ((derived red.smooth).alongHom ι.frobeniusTwist).rep.Intertwines
      (derived redH.smooth).rep ι.pullExt.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp (derived_over ι redH.smooth red.smooth) v x
  exact of_split redH (G.scalarExt_extends E)
    (changed_along redH ι (G.scalarExt_extends E) (derived_factor (G := G) red.smooth)
      (derived_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarExt_coaction E))
    (extPart_scalar redH ι E q (m-1)) (extPart_scalar redH ι E q m)
    (extJoint_scalar redH ι E q (m-1)) (extJoint_scalar redH ι E q m)
    (extPart_strict redH ι red hι q (m-1)) (extPart_strict redH ι red hι q m)
    ((GaloisLayer.extBasis redH ι red).mono q (by omega)) hf
    (GaloisLayer.ext_stable redH ι red q (m-1)) (GaloisLayer.ext_stable redH ι red q m)
    (GroundSequence.ext_split (redH.extendField E) (ι.scalarExtension E) (red.extendField E)
      d (levi_tower redH red hι E) hs q m)

theorem ext_split (q : ℕ) (m : ℤ) :
    Nonempty (SplitLayers ((derived red.smooth).alongHom ι.frobeniusTwist).rep
      (derived redH.smooth).rep
      (extPart_strict redH ι red hι q (m-1)) (extPart_strict redH ι red hι q m)) := by
  obtain ⟨E,_,_,_,_,ht⟩ := SplitField.split_galois (L := AlgebraicClosure K) redH
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  obtain ⟨d⟩ := (ht.flag (redH.extendField E)).data_exists
    ((redH.extendField E).extendField (AlgebraicClosure K))
  exact ext_split_chart redH ι red hι d (ht.matches (redH.extendField E)) q m

end
end PhaseTwo.LayerSplit
