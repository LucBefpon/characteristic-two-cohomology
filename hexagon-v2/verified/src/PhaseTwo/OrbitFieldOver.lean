import PhaseTwo.OrbitFieldTower
import PhaseTwo.OrbitFieldRational

/-! # Matching the two closure ideals in a tower with a common geometric point -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open LineField
variable (E : Type) [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [CharP E 2]

structure Over (red : G.Reductive) (x : Null (G.extendField L))
    (y : Null ((G.extendField E).extendField L)) : Prop where
  cone : ∀ a : G.Cone, atNull x (G.scalarCone L red.smooth a) = atNull y
    ((G.extendField E).scalarCone L (red.extendField E).smooth (G.scalarCone E red.smooth a))
  group : ∀ b : G.Involutions, atE (red.extendField L) x (G.scalarI L b) =
    atE ((red.extendField E).extendField L) y ((G.extendField E).scalarI L (G.scalarI E b))

theorem over (red : G.Reductive) (x : Null (G.extendField L)) :
    ∃ y : Null ((G.extendField E).extendField L), Over E red x y := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨hc',hi'⟩ := Geometric.reductions (R := E) red
  obtain ⟨hc'',hi''⟩ := Geometric.reductions (R := L) (red.extendField E)
  let p := (G.scalarCone_extends L red.smooth).point (atNull x)
  let q := (G.scalarI_extends L).point (atE (red.extendField L) x)
  let p' := FieldTest.lift (G.scalarCone_extends E red.smooth) p
  let q' := FieldTest.lift (G.scalarI_extends E) q
  let p'' := FieldTest.lift ((G.extendField E).scalarCone_extends L (red.extendField E).smooth) p'
  let q'' := FieldTest.lift ((G.extendField E).scalarI_extends L) q'
  have he : Paired ((red.extendField E).extendField L) p'' q'' :=
    (paired_lift (red.extendField E) L p' q').mpr ((paired_lift red E p q).mpr
      (paired_geometric red L x))
  obtain ⟨y,hy⟩ := (nullPoints ((G.extendField E).extendField L)).surjective p''
  change atNull y = p'' at hy
  rw [← hy] at he
  have hz : atE ((red.extendField E).extendField L) y = q'' :=
    (exponential _ y).right he
  refine ⟨y,fun a => ?_,fun b => ?_⟩
  · rw [hy]
    exact ((FieldTest.lift_apply _ p' _).trans (FieldTest.lift_apply _ p _)).symm
  rw [hz]
  exact ((FieldTest.lift_apply _ q' _).trans (FieldTest.lift_apply _ q _)).symm

variable {E} {y : Null ((G.extendField E).extendField L)}

theorem Over.cone_iff (h : Over E red x y) (I : Ideal G.Cone) :
    ConeForm red I x ↔ ConeForm (red.extendField E) (I.map (G.scalarCone E red.smooth)) y := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨hc',hi'⟩ := Geometric.reductions (R := E) red
  obtain ⟨hc'',hi''⟩ := Geometric.reductions (R := L) (red.extendField E)
  rw [ConeForm,ConeForm,cone_eq red.smooth,cone_eq (red.extendField E).smooth]
  exact ideal_tower (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (G.scalarCone_extends E red.smooth)
    ((G.extendField E).scalarCone_extends L (red.extendField E).smooth)
    (fun _ _ _ _ _ => G.scalarCone_point E red.smooth)
    (fun _ _ _ _ _ => (G.extendField E).scalarCone_point L (red.extendField E).smooth) h.cone I

theorem Over.group_iff (h : Over E red x y) (J : Ideal G.Involutions) :
    GroupForm red J x ↔ GroupForm (red.extendField E) (J.map (G.scalarI E)) y := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨hc',hi'⟩ := Geometric.reductions (R := E) red
  obtain ⟨hc'',hi''⟩ := Geometric.reductions (R := L) (red.extendField E)
  exact ideal_tower (G.scalarI_extends L) (G.scalarI_point L red.smooth) (G.scalarI_extends E)
    ((G.extendField E).scalarI_extends L) (G.scalarI_point E red.smooth)
    ((G.extendField E).scalarI_point L (red.extendField E).smooth) h.group J

end
end PhaseTwo.OrbitField
