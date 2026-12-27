import PhaseTwo.OrbitFieldStabilizerTransport

/-! # Scalar invariance of the two ground tests and their numerical values -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]

theorem cone_number_scalar (p : Null G) :
    coneNumber (red.extendField E) (extendNull red E p) = coneNumber red p := by
  let L := AlgebraicClosure E
  let := Algebra.compHom L (algebraMap K E)
  let := IsScalarTower.of_compHom K E L
  let e := G.towerIso E L
  let z := extendNull red L p
  let u := expPoint (red.extendField L) z
  let z' := extendNull (red.extendField E) L (extendNull red E p)
  let u' : Invol ((G.extendField E).extendField L) :=
    ⟨e.hom.point u.val,by rw [← map_pow,u.property,map_one]⟩
  have hz : e.hom.tangent z.val = z'.val := tower_null E L red p
  have hu : e.hom.point u.val = u'.val := rfl
  have hp : Pair (red.extendField L) z u := SquarePair.exponential _ _
  have hp' := (iso_pair e (red.extendField L) ((red.extendField E).extendField L) hz hu).mp hp
  have ht := forward_number (red.extendField E) hp'
  have hd := iso_dimension e hz hu
  rw [hd,vector_null E red p,ad_dimension] at ht
  exact Nat.add_right_cancel (ht.trans (forward_number red hp).symm)

theorem group_number_scalar (q : Invol G) :
    groupNumber (red.extendField E) (extendGroup E q) = groupNumber red q := by
  let L := AlgebraicClosure E
  let := Algebra.compHom L (algebraMap K E)
  let := IsScalarTower.of_compHom K E L
  let e := G.towerIso E L
  let u := extendGroup L q
  let z := psiPoint (red.extendField L) u
  let u' := extendGroup L (extendGroup E q)
  let z' := Rep.lieImage e.hom z
  have hz : e.hom.tangent z.val = z'.val := rfl
  have hu : e.hom.point u.val = u'.val := tower_group E L q.val
  have hp : Pair (red.extendField L) z u := SquarePair.logarithm _ _
  have hp' := (iso_pair e (red.extendField L) ((red.extendField E).extendField L) hz hu).mp hp
  have ht := backward_number (red.extendField E) hp'
  rw [iso_dimension e hz hu] at ht
  exact Nat.add_right_cancel (ht.trans ((Ad_dimension E q.val).trans (backward_number red hp).symm))

theorem cone_test_scalar (p : Null G) :
    ConeTest (red.extendField E) (extendNull red E p) ↔ ConeTest red p := by
  rw [← cone_number_zero,← cone_number_zero,cone_number_scalar]

theorem group_test_scalar (q : Invol G) :
    GroupTest (red.extendField E) (extendGroup E q) ↔ GroupTest red q := by
  rw [← group_number_zero,← group_number_zero,group_number_scalar]

theorem independent_numbers (F : Type) [Field F] [Algebra K F] [CharP F 2]
    {p : Null G} {q : Invol G} (h : Match red p q) :
    coneNumber (red.extendField E) (extendNull red E p) =
      groupNumber (red.extendField F) (extendGroup F q) := by
  rw [cone_number_scalar,group_number_scalar,matched_number red h]

end
end PhaseTwo.OrbitFieldStabilizer
