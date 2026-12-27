import PhaseTwo.OrbitFieldStabilizerTower
import PhaseTwo.OrbitFieldStabilizerRational

/-! # Ground-field orbit differentials, geometric stabilizers, and dense-orbit tests -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open OrbitField CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
variable {p : Null G} {q : Invol G}

theorem criteria (hp : Dense red p) (hq : DenseInvol red q) : List.TFAE [
    DerivedCover.Absolute red, coneNumber red p = 0, groupNumber red q = 0,
    ConeTest red p, GroupTest red q, AbstractVarietyIso K G, StableAbstractVarietyIso K G,
    A1Contractible K G.Involutions,
    ∃! ψ, Ground.GeometricIntegration red (AlgebraicClosure K) ψ] := by
  tfae_have 2 ↔ 4 := cone_number_zero red p
  tfae_have 3 ↔ 5 := group_number_zero red q
  tfae_have 4 ↔ 1 := dense_cone_test red hp
  tfae_have 5 ↔ 1 := dense_group_test red hq
  tfae_have 1 ↔ 6 := (theoremD_scheme_field red).out 1 2
  tfae_have 1 ↔ 7 := (theoremD_scheme_field red).out 1 3
  tfae_have 1 ↔ 8 := (theoremD_scheme_field red).out 1 4
  tfae_have 1 ↔ 9 := (theoremD_scheme_field red).out 1 5
  tfae_finish

/-- A single finite Galois extension provides dense representatives for both tests.
No assumption that these two representatives are paired is needed. -/
theorem finite_tests :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ (p : Null (G.extendField E)) (q : Invol (G.extendField E)),
        Dense (red.extendField E) p ∧ DenseInvol (red.extendField E) q ∧
        Match (red.extendField E) p q ∧
        coneNumber (red.extendField E) p = groupNumber (red.extendField E) q ∧
        (coneNumber (red.extendField E) p = 0 ↔ DerivedCover.Absolute red) ∧
        (groupNumber (red.extendField E) q = 0 ↔ DerivedCover.Absolute red) := by
  obtain ⟨E,hf,hg,hs⟩ := SplitField.uniform red
  obtain ⟨x,y,hx,hy,h⟩ := dense_split (red.extendField E) (hs (AlgebraicClosure E))
  have he : DerivedCover.Absolute (red.extendField E) ↔ DerivedCover.Absolute red :=
    (theoremD_extension E red).out 2 1
  exact ⟨E,hf,hg,x,y,hx,hy,h,matched_number _ h,((criteria _ hx hy).out 2 1).trans he,
    ((criteria _ hx hy).out 3 1).trans he⟩

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
theorem geometric_comparison (h : Match red p q) :
    coneRank red p = groupRank red q ∧ coneNumber red p = groupNumber red q ∧
    ∃ g : (G.extendField L).Point L,
      g⁻¹ * (expPoint (red.extendField L) (extendNull red L p)).val * g = extendPoint L q.val ∧
      Carries g ((LieStab red p).ideal.radical.map (Scalar.incl K L A)).radical
        ((GroupStab red q).ideal.radical.map (Scalar.incl K L A)).radical ∧
      (Carries g ((LieStab red p).ideal.map (Scalar.incl K L A))
        ((GroupStab red q).ideal.map (Scalar.incl K L A)) ↔ coneNumber red p = 0) := by
  obtain ⟨g,hg,hc⟩ := conjugate_after red h L
  exact ⟨matched_rank red h,matched_number red h,g,hg,hc,(transports_full red hg).symm⟩

theorem representatives {x : Null (G.extendField L)} (r : HasReps red x) :
    ∃ (p : Null G) (q : Invol G), Forms red (coneIdealAt red p) (groupIdealAt red q) x ∧
      Match red p q ∧ coneRank red p = groupRank red q ∧ coneNumber red p = groupNumber red q ∧
      (ConeTest red p ↔ GroupTest red q) ∧
      ∃ g : (G.extendField L).Point L,
        g⁻¹ * (expPoint (red.extendField L) (extendNull red L p)).val * g = extendPoint L q.val ∧
        Carries g (LieStab (red.extendField L) (extendNull red L p)).ideal.radical
          (GroupStab (red.extendField L) (extendGroup L q)).ideal.radical := by
  obtain ⟨u,v,f⟩ := r.forms
  have h := forms_match red f
  exact ⟨u,v,f,h,matched_rank red h,matched_number red h,matched_iff red h,conjugate_reductions red h L⟩

end
end PhaseTwo.OrbitFieldStabilizer
