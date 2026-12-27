import PhaseTwo.Minor
import PhaseTwo.Loop
import PhaseTwo.Ground
import PhaseTwo.ACSubdiagram
import PhaseTwo.DefectGood
import PhaseTwo.RepIntegration

/-!
# The étale obstruction and the reduction to the three small diagrams

Contraction detects the kernel on every based root datum, even without
an equivariant contraction. A failure of D(4) surviving this test produces
an actual reductive Levi with a controlled diagram.
-/
namespace PhaseTwo.Criteria
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

section Closed

variable [IsAlgClosed K] {F : G.Flag}

theorem first_five (red : G.Reductive) :
    List.TFAE [HasDominantEquivariantRationalMapSymm red, ExpIsVarietyIso red,
      ExpActsTriviallyOnKerAd red, TypeACEtaleCover red, ConeOrNormHasGoodFiltration red,
      ∃ x, DenseConeOrbit red x ∧ FixesKernelAt red x] := by
  tfae_have 1 → 4 := fun h => (independent_iff_typeACEtaleCover red).mp
    (dominantRationalSymm_implies_cascadeCorootsMod2Indep red h)
  tfae_have 4 → 2 := iso_of_typeACEtaleCover red
  tfae_have 2 → 3 := expIsVarietyIso_implies_actsTrivially red
  tfae_have 3 → 1 := fun h => (cascadeCorootsMod2Indep_iff_dominantRationalSymm red).mp
    (expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep red h)
  tfae_have 5 ↔ 4 := (DefectGood.cone_good_iff_indep red).trans
    (independent_iff_typeACEtaleCover red)
  tfae_have 6 ↔ 4 := (exists_dense_test_iff red).trans (independent_iff_typeACEtaleCover red)
  tfae_finish

theorem etale_of_contraction (red : G.Reductive) (hc : A1Contractible K G.Involutions)
    (d : F.Data) : EtaleDerivedCover d := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  exact (etale_iff_saturated rank.support).mpr
    (Loop.saturated_of_contraction red (Minor.homotopy_law red) hc d)

theorem small_if_failure (red : G.Reductive)
    (he : ∀ (F : G.Flag) (d : F.Data), EtaleDerivedCover d) (hn : ¬ TypeACEtaleCover red) :
    ∃ H : Subgroup (G.Point K), (Hull.scheme H).Reductive ∧ IsLevi (Hull.incl H) ∧
      ∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data), SmallDiagram dL ∧ SimpleSaturated dL := by
  by_contra h
  apply hn
  intro F d
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hs := (etale_iff_saturated rank.support).mp (he F d)
  refine ⟨(rowBound_iff_typeAC rank.support).mp ?_,he F d⟩
  exact Classical.byContradiction fun hr => h (exists_small_levi red hs hr)

theorem small_of_contraction (red : G.Reductive) (hc : A1Contractible K G.Involutions)
    (hn : ¬ TypeACEtaleCover red) :
    ∃ H : Subgroup (G.Point K), (Hull.scheme H).Reductive ∧ IsLevi (Hull.incl H) ∧
      (∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data), SmallDiagram dL ∧ SimpleSaturated dL) ∧
      ¬ Nonempty (Parity.RationalTest (Hull.scheme H)) := by
  obtain ⟨H,redL,hι,hs⟩ := small_if_failure red (fun _ d => etale_of_contraction red hc d) hn
  refine ⟨H,redL,hι,hs,?_⟩
  rintro ⟨t⟩
  obtain ⟨t'⟩ := Parity.rational_test_of_levi redL red hι t
  exact Parity.rational_not_contractible t' hc

end Closed

theorem etale_of_stable (red : G.Reductive) (hi : StableAbstractVarietyIso K G)
    (F : (G.extendField (AlgebraicClosure K)).Flag) (d : F.Data) :
    EtaleDerivedCover d :=
  etale_of_contraction (red.extendField (AlgebraicClosure K))
    (Ground.geometric_contraction_of_stable red hi) d

end
end PhaseTwo.Criteria
