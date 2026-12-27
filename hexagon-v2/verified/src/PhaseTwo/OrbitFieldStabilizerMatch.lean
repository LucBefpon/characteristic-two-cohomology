import PhaseTwo.OrbitFieldStabilizerCommon
import PhaseTwo.OrbitFieldPartner

/-! # An intrinsic criterion for matching independent orbit representatives -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open OrbitField
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

abbrev coneIdealAt (p : Null G) := Orbit.ideal (G.coneAction red.smooth) (atNull p)

abbrev groupIdealAt (q : Invol G) :=
  Orbit.ideal (G.involutionAction red.smooth) (involutionEval q.val q.property)

/-- The orbit closures are paired. The representatives need not be paired as points. -/
def Match (red : G.Reductive) (p : Null G) (q : Invol G) : Prop :=
  (coneIdealAt red p).comap (SquarePair.forward red) = groupIdealAt red q

theorem pair_matches {p : Null G} {q : Invol G} (hp : Pair red p q) : Match red p q := by
  let := Smooth.reduced (G := G) red.smooth
  exact Ideal.ext (pull_forward hp)

variable {L : Type} [Field L] [Algebra K L] [CharP L 2]

theorem cone_form [IsAlgClosed L] (p : Null G) : ConeForm red (coneIdealAt red p) (extendNull red L p) := by
  let := (Geometric.reductions (R := L) red).1
  rw [ConeForm,cone_eq red.smooth]
  exact ideal_map (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (extendNull_apply red L p)

theorem group_map (q : Invol G) :
    (groupIdealAt red q).map (G.scalarI L) = groupIdealAt (red.extendField L) (extendGroup L q) := by
  let := (Geometric.reductions (R := L) red).2
  exact ideal_map (G.scalarI_extends L) (G.scalarI_point L red.smooth) (extendGroup_apply L q)

theorem cone_map (p : Null G) :
    (coneIdealAt red p).map (G.scalarCone L red.smooth) =
      coneIdealAt (red.extendField L) (extendNull red L p) := by
  let := (Geometric.reductions (R := L) red).1
  exact ideal_map (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (extendNull_apply red L p)

variable [IsAlgClosed L] {p : Null G} {q : Invol G}

theorem forms_match {x : Null (G.extendField L)}
    (h : Forms red (coneIdealAt red p) (groupIdealAt red q) x) : Match red p q :=
  h.group_comap

theorem match_forms (h : Match red p q) :
    Forms red (coneIdealAt red p) (groupIdealAt red q) (extendNull red L p) := by
  rw [← show (coneIdealAt red p).comap (SquarePair.forward red) = _ from h]
  exact (cone_form red p).pair

theorem match_iff :
    Match red p q ↔ IsConj (expPoint (red.extendField L) (extendNull red L p)).val
      (extendPoint L q.val) := by
  constructor
  · intro h
    apply group_conjugate (red.extendField L)
      (expPoint (red.extendField L) (extendNull red L p)) (extendGroup L q)
    exact (match_forms red (L := L) h).group.symm.trans (group_map red q)
  intro h
  obtain ⟨_,k⟩ := group_rep red h
  exact forms_match red ⟨cone_form red p,k⟩

theorem match_backward :
    Match red p q ↔ (groupIdealAt red q).comap (SquarePair.backward red) = coneIdealAt red p := by
  let E := AlgebraicClosure K
  constructor
  · intro h
    exact (match_forms red (L := E) h).cone_comap
  intro h
  obtain ⟨x,hx⟩ := OrbitField.group_rational E red (involutionEval q.val q.property)
  have hc : ConeForm red (coneIdealAt red p) x := by
    rw [← h]
    exact hx.partner
  exact (Forms.group_comap ⟨hc,hx⟩)

end
end PhaseTwo.OrbitFieldStabilizer

