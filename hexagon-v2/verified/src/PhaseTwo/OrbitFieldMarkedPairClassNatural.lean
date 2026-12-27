import PhaseTwo.OrbitFieldMarkedPairClassBase

/-! Over a splitting field the finite quotients are constant under base change. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]
    (h : SplitField.Marked G L)

include h

theorem coneScalar_bijective : Function.Bijective (coneScalar red E) := by
  refine ⟨coneScalar_injective red E,fun y => ?_⟩
  obtain ⟨i,hi⟩ := cone_onto red E h (coneLabel (red.extendField E) y)
  obtain ⟨x,hx⟩ := coneLabel_onto red h i
  refine ⟨x,(coneLabel _).injective ?_⟩
  rw [coneScalar_label,hx,hi]

theorem groupScalar_bijective : Function.Bijective (groupScalar red E) := by
  refine ⟨groupScalar_injective red E,fun y => ?_⟩
  obtain ⟨i,hi⟩ := group_onto red E h (groupLabel (red.extendField E) y)
  obtain ⟨x,hx⟩ := groupLabel_onto red h i
  refine ⟨x,(groupLabel _).injective ?_⟩
  rw [groupScalar_label,hx,hi]

theorem natural {T : Type} [Field T] [Algebra E T] [CharP T 2] [IsAlgClosed T]
    (h' : SplitField.Marked (G.extendField E) T) (u : ConeClasses red) :
    correspondence (red.extendField E) h' (coneScalar red E u) =
      groupScalar red E (correspondence red h u) := by
  obtain ⟨p,q,hp,_,hc,hg⟩ := realizes_class red h u
  rw [← hg,← hc,coneScalar_apply,groupScalar_apply]
  exact correspondence_pair _ h' ((pair_extend E red p q).mpr hp)

end
end PhaseTwo.OrbitFieldMarkedPair
