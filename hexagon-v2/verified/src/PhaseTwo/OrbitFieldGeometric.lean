import PhaseTwo.OrbitFieldOver
import PhaseTwo.OrbitFieldMarked

/-!
# Changing the algebraically closed field in the orbit condition

Passage from the ground to an arbitrary intermediate field and then
to a common overfield is detected on the orbit ideals themselves.
-/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open Orbit OrbitFieldSplit
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hx : FieldTest.Compatible h X Y)
variable {E D U : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [CommRing D] [Algebra E D] [CommRing U] [Algebra L U]
    {i : B →+* D} {k : D →+* U} (v : Scalar.Extends K E i) (w : Scalar.Extends E L k)
    {T : (G.extendField E).AlgebraAction D}
    {Z : ((G.extendField E).extendField L).AlgebraAction U}
    (ht : FieldTest.Compatible v X T) (hz : FieldTest.Compatible w T Z)
    {p : C →ₐ[L] L} {q : U →ₐ[L] L} (hp : ∀ b, p (j b) = q (k (i b)))

include h hx ht hz in
theorem geometric_tower (I : Ideal B) :
    IsGeometric j Y I ↔ IsGeometric k Z (I.map i) := by
  constructor
  · rintro ⟨p,he⟩
    let q := FieldTest.lift (HeightField.compose v w) (h.point p)
    have hp (b : B) : p (j b) = q (k (i b)) :=
      (FieldTest.lift_apply (HeightField.compose v w) (h.point p) b).symm
    exact ⟨q,(ideal_tower h hx v w ht hz hp I).mp he⟩
  rintro ⟨q,he⟩
  let p := FieldTest.lift h ((HeightField.compose v w).point q)
  have hp (b : B) : p (j b) = q (k (i b)) :=
    FieldTest.lift_apply h ((HeightField.compose v w).point q) b
  exact ⟨p,(ideal_tower h hx v w ht hz hp I).mpr he⟩

theorem ideal_injective {I J : Ideal B} (h : Scalar.Extends K L j)
    (he : I.map j = J.map j) : I = J := by
  ext b
  rw [← h.map_mem_iff,← h.map_mem_iff (I := J),he]

section
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable [CharP K 2] [Algebra.FiniteType K A] [CharP E 2] [CharP L 2] [IsAlgClosed L]
    {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}

omit [IsAlgClosed L] in
theorem ConeForm.eq (h : ConeForm red I x) {I' : Ideal G.Cone} (h' : ConeForm red I' x) :
    I = I' := by
  let := (Geometric.reductions (R := L) red).1
  exact ideal_injective (G.scalarCone_extends L red.smooth) (h.trans h'.symm)

theorem GroupForm.eq (h : GroupForm red J x) {J' : Ideal G.Involutions} (h' : GroupForm red J' x) :
    J = J' := by
  let := (Geometric.reductions (R := L) red).2
  exact ideal_injective (G.scalarI_extends L) (h.trans h'.symm)

theorem ConeForm.representative (h : ConeForm red I x) (m : SplitField.Marked G L) :
    ∃ p, I = ideal (G.coneAction red.smooth) p := by
  obtain ⟨_,_,f⟩ := (marked_reps red m x).forms
  exact ⟨_,h.eq f.cone⟩

theorem GroupForm.representative (h : GroupForm red J x) (m : SplitField.Marked G L) :
    ∃ q, J = ideal (G.involutionAction red.smooth) q := by
  obtain ⟨_,_,f⟩ := (marked_reps red m x).forms
  exact ⟨_,h.eq f.group⟩

theorem cone_tower (red : G.Reductive) (E : Type) [Field E] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] [CharP E 2] :
    (∃ x : Null (G.extendField L), ConeForm red I x) ↔
    ∃ y : Null ((G.extendField E).extendField L),
      ConeForm (red.extendField E) (I.map (G.scalarCone E red.smooth)) y := by
  obtain ⟨hc,_⟩ := Geometric.reductions (R := L) red
  obtain ⟨hc',_⟩ := Geometric.reductions (R := E) red
  obtain ⟨hc'',_⟩ := Geometric.reductions (R := L) (red.extendField E)
  rw [← geometric_cone,← geometric_cone]
  exact geometric_tower (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (G.scalarCone_extends E red.smooth)
    ((G.extendField E).scalarCone_extends L (red.extendField E).smooth)
    (fun _ _ _ _ _ => G.scalarCone_point E red.smooth)
    (fun _ _ _ _ _ => (G.extendField E).scalarCone_point L (red.extendField E).smooth) I

theorem group_tower (red : G.Reductive) (E : Type) [Field E] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] [CharP E 2] :
    (∃ x : Null (G.extendField L), GroupForm red J x) ↔
    ∃ y : Null ((G.extendField E).extendField L),
      GroupForm (red.extendField E) (J.map (G.scalarI E)) y := by
  obtain ⟨_,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨_,hi'⟩ := Geometric.reductions (R := E) red
  obtain ⟨_,hi''⟩ := Geometric.reductions (R := L) (red.extendField E)
  rw [← geometric_group,← geometric_group]
  exact geometric_tower (G.scalarI_extends L) (G.scalarI_point L red.smooth) (G.scalarI_extends E)
    ((G.extendField E).scalarI_extends L) (G.scalarI_point E red.smooth)
    ((G.extendField E).scalarI_point L (red.extendField E).smooth) J

end
end
end PhaseTwo.OrbitField
