import PhaseTwo.OrbitFieldMarkedPairBase
import PhaseTwo.OrbitFieldMarkedPairChart

/-! For a split group both finite orbit posets are unchanged by every field extension. -/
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

theorem cone_onto : Function.Surjective (coneBase red E) := by
  let T := AlgebraicClosure E
  let := Algebra.compHom T (algebraMap K E)
  let := IsScalarTower.of_compHom K E T
  intro J
  obtain ⟨y,hy⟩ := J.property
  obtain ⟨x,hx⟩ := under (L := T) red E y
  obtain ⟨i,hi,_⟩ := unique_label red (marked red h) x
  exact ⟨i,Subtype.ext (((hx.cone_iff _).mp hi).eq hy)⟩

theorem group_onto : Function.Surjective (groupBase red E) := by
  intro J
  obtain ⟨i,hi⟩ := cone_onto red E h (order (red.extendField E) J)
  exact ⟨(order red).symm i,by rw [← inverse_base,hi,OrderIso.symm_apply_apply]⟩

def coneEquiv (h : SplitField.Marked G L) : coneClosures red ≃o coneClosures (red.extendField E) :=
  OrderIso.ofSurjective (coneBase red E) (cone_onto red E h)

def groupEquiv (h : SplitField.Marked G L) :
    involutionClosures red ≃o involutionClosures (red.extendField E) :=
  OrderIso.ofSurjective (groupBase red E) (group_onto red E h)

theorem coneEquiv_apply (i : coneClosures red) :
    (coneEquiv red E h i).val = i.val.map (G.scalarCone E red.smooth) := rfl

theorem groupEquiv_apply (i : involutionClosures red) :
    (groupEquiv red E h i).val = i.val.map (G.scalarI E) := rfl

theorem order_equiv (J : involutionClosures red) :
    order (red.extendField E) (groupEquiv red E h J) = coneEquiv red E h (order red J) :=
  order_base red E J

end
end PhaseTwo.OrbitFieldMarkedPair
