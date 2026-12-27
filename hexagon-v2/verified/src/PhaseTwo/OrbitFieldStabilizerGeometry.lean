import PhaseTwo.OrbitFieldStabilizerConjugate
import PhaseTwo.OrbitFieldStabilizerScalar

/-! # Geometric conjugacy of reduced stabilizers, including the embedded group schemes -/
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

abbrev coneSub (p : Null G) := (G.coneAction red.smooth).stabilizer (atNull p)
abbrev groupSub (q : Invol G) :=
  (G.involutionAction red.smooth).stabilizer (involutionEval q.val q.property)

theorem smooth_closed [IsAlgClosed K] (p : Null G) (q : Invol G) :
    G.Connected (coneSub red p : Set (G.Point K)) ∧
    G.Connected (groupSub red q : Set (G.Point K)) ∧
    (Hull.scheme (coneSub red p)).Smooth ∧ (Hull.scheme (groupSub red q)).Smooth := by
  have h₁ := Rep.cone_stabilizer_connected red p.property
  have h₂ := Rep.involution_stabilizer_connected red q.property
  exact ⟨h₁,h₂,Hull.smooth _ h₁,Hull.smooth _ h₂⟩

variable {p : Null G} {q : Invol G} (h : Match red p q)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
include h

theorem conjugate_reductions :
    ∃ g : (G.extendField L).Point L,
      g⁻¹ * (expPoint (red.extendField L) (extendNull red L p)).val * g = extendPoint L q.val ∧
      Carries g (LieStab (red.extendField L) (extendNull red L p)).ideal.radical
        (GroupStab (red.extendField L) (extendGroup L q)).ideal.radical :=
  CReview.reduced_conjugate (red.extendField L) (extendNull red L p)
    (extendGroup L q).property ((match_iff red).mp h)

theorem conjugate_after :
    ∃ g : (G.extendField L).Point L,
      g⁻¹ * (expPoint (red.extendField L) (extendNull red L p)).val * g = extendPoint L q.val ∧
      Carries g ((LieStab red p).ideal.radical.map (Scalar.incl K L A)).radical
        ((GroupStab red q).ideal.radical.map (Scalar.incl K L A)).radical := by
  simp only [radical_base,lie_ideal,group_ideal]
  exact conjugate_reductions red h L

theorem conjugate_groups :
    ∃ g : (G.extendField L).Point L,
      g⁻¹ * (expPoint (red.extendField L) (extendNull red L p)).val * g = extendPoint L q.val ∧
      let H := coneSub (red.extendField L) (extendNull red L p)
      let J := groupSub (red.extendField L) (extendGroup L q)
      Hull.ideal J = (Hull.ideal H).comap (conjugate g).pull ∧
      ∃ e : (Hull.scheme H).Isomorphism (Hull.scheme J),
        (Hull.incl J).comp e.hom = (conjugate g).comp (Hull.incl H) := by
  obtain ⟨g,hg,hc⟩ := conjugate_reductions red h L
  rw [LieStab,GroupStab,stabilizer_radical,stabilizer_radical] at hc
  exact ⟨g,hg,hc.equations,hc.hull⟩

end
end PhaseTwo.OrbitFieldStabilizer

