import PhaseTwo.OrbitFieldMarkedPairEquiv

/-! Geometric conjugacy classes of rational points under any field extension. -/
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

def coneScalar : ConeClasses red → ConeClasses (red.extendField E) :=
  Quotient.lift (fun p => coneClass (red.extendField E) (extendNull red E p)) (by
    intro p q hp
    apply (coneLabel (red.extendField E)).injective
    apply Subtype.ext
    change coneIdealAt (red.extendField E) (extendNull red E p) = coneIdealAt (red.extendField E) (extendNull red E q)
    rw [← cone_map,← cone_map,show coneIdealAt red p = coneIdealAt red q from hp])

def groupScalar : GroupClasses red → GroupClasses (red.extendField E) :=
  Quotient.lift (fun p => groupClass (red.extendField E) (extendGroup E p)) (by
    intro p q hp
    apply (groupLabel (red.extendField E)).injective
    apply Subtype.ext
    change groupIdealAt (red.extendField E) (extendGroup E p) = groupIdealAt (red.extendField E) (extendGroup E q)
    rw [← group_map red,← group_map red,show groupIdealAt red p = groupIdealAt red q from hp])

theorem coneScalar_apply (p : Null G) :
    coneScalar red E (coneClass red p) = coneClass (red.extendField E) (extendNull red E p) :=
  rfl

theorem groupScalar_apply (q : Invol G) :
    groupScalar red E (groupClass red q) = groupClass (red.extendField E) (extendGroup E q) :=
  rfl

theorem coneScalar_label (x : ConeClasses red) :
    coneLabel (red.extendField E) (coneScalar red E x) = coneBase red E (coneLabel red x) := by
  induction x using Quotient.inductionOn with
  | _ p => exact Subtype.ext (cone_map red p).symm

theorem groupScalar_label (x : GroupClasses red) :
    groupLabel (red.extendField E) (groupScalar red E x) = groupBase red E (groupLabel red x) := by
  induction x using Quotient.inductionOn with
  | _ p => exact Subtype.ext (group_map red p).symm

theorem coneScalar_injective : Function.Injective (coneScalar red E) := by
  intro x y h
  apply (coneLabel red).injective
  apply (coneBase red E).injective
  rw [← coneScalar_label,← coneScalar_label,h]

theorem groupScalar_injective : Function.Injective (groupScalar red E) := by
  intro x y h
  apply (groupLabel red).injective
  apply (groupBase red E).injective
  rw [← groupScalar_label,← groupScalar_label,h]

end
end PhaseTwo.OrbitFieldMarkedPair
