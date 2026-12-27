import PhaseTwo.OrbitFieldPair
import PhaseTwo.OrbitFieldSplitRational
import PhaseTwo.ConeScaleBase

/-! # Rational representatives and the two geometric orbit conditions -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
open LineField OrbitFieldSplit
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {red : G.Reductive}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
variable (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
variable {p : G.Cone →ₐ[K] K} {q : G.Involutions →ₐ[K] K}

theorem geometric_cone (red : G.Reductive) :
    IsGeometric (G.scalarCone L red.smooth) ((G.extendField L).coneAction (red.extendField L).smooth) I ↔
      ∃ x : Null (G.extendField L), ConeForm red I x := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨x,rfl⟩ := (nullPoints (G.extendField L)).surjective p
    refine ⟨x,?_⟩
    rw [ConeForm,cone_eq red.smooth]
    exact h
  rintro ⟨x,h⟩
  exact ⟨atNull x,h.trans (cone_eq red.smooth x)⟩

omit [CharP K 2] in
theorem geometric_group (red : G.Reductive) :
    IsGeometric (G.scalarI L) ((G.extendField L).involutionAction (red.extendField L).smooth) J ↔
      ∃ x : Null (G.extendField L), GroupForm red J x := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨p,rfl⟩ := (SquarePair.points (red.extendField L) L).surjective q
    obtain ⟨x,rfl⟩ := (nullPoints (G.extendField L)).surjective p
    change J.map _ = ideal _ (SquarePair.points _ _ (atNull x)) at h
    rw [atNull,points_closed] at h
    exact ⟨x,h⟩
  rintro ⟨x,h⟩
  exact ⟨atE (red.extendField L) x,h⟩

theorem cone_rational (red : G.Reductive) (p : G.Cone →ₐ[K] K) :
    ∃ x : Null (G.extendField L), ConeForm red (ideal (G.coneAction red.smooth) p) x := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  exact (geometric_cone L red).mp (IsGeometric.rational (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) p)

theorem group_rational (red : G.Reductive) (q : G.Involutions →ₐ[K] K) :
    ∃ x : Null (G.extendField L), GroupForm red (ideal (G.involutionAction red.smooth) q) x := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  exact (geometric_group L red).mp (IsGeometric.rational (G.scalarI_extends L)
    (G.scalarI_point L red.smooth) q)

theorem forms_rational (h : Paired red p q) :
    ∃ x : Null (G.extendField L), Forms red (ideal (G.coneAction red.smooth) p)
      (ideal (G.involutionAction red.smooth) q) x := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  let p' := FieldTest.lift (G.scalarCone_extends L red.smooth) ((Algebra.ofId K L).comp p)
  let q' := FieldTest.lift (G.scalarI_extends L) ((Algebra.ofId K L).comp q)
  obtain ⟨x,hx⟩ := (nullPoints (G.extendField L)).surjective p'
  change atNull x = p' at hx
  have he : Paired (red.extendField L) p' q' :=
    (paired_lift red L _ _).mpr (h.map (Algebra.ofId K L))
  rw [← hx] at he
  have hy : atE (red.extendField L) x = q' := (exponential (red.extendField L) x).right he
  refine ⟨x,?_,?_⟩
  · rw [ConeForm,cone_eq red.smooth,show coneEval x.val x.property = p' from hx]
    exact ideal_base (G.scalarCone_extends L red.smooth)
      (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) p
  rw [GroupForm,groupIdeal,hy]
  exact ideal_base (G.scalarI_extends L) (G.scalarI_point L red.smooth) q

end
end PhaseTwo.OrbitField
