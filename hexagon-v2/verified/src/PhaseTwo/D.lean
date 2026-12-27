import PhaseTwo.DKernel
import PhaseTwo.DRelative
import PhaseTwo.ACSmallTest

/-!
# Theorem D on the full varieties

All six conditions, the dense point test, stable isomorphism, and affine
line contraction. The absolute type criterion, stable and ordinary
isomorphism, and contraction are equivalent over an arbitrary field.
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
variable [IsAlgClosed K]

theorem of_contraction (red : G.Reductive) (hc : A1Contractible K G.Involutions) :
    TypeACEtaleCover red := by
  by_contra hn
  obtain ⟨H,redL,_,⟨_,_,hs,hsat⟩,ht⟩ := small_of_contraction red hc hn
  exact ht (small_test redL hs hsat)

/-- A genuine normalization with rational good filtrations. -/
def GoodNormalization (red : G.Reductive) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Y : G.AlgebraAction R) (i : G.Cone →ₐ[K] R),
    Normalizes (G.coneAction red.smooth) Y i ∧
    ∀ (F : G.Flag) (d : F.Data), ∃ J : d.GoodFiltration Y,
      J.Rational (G.separating_of_smooth red.smooth)

theorem normalized_iff (red : G.Reductive) :
    GoodNormalization red ↔ ConeOrNormHasGoodFiltration red := by
  constructor
  · rintro ⟨R,_,_,Y,i,h,hg⟩
    exact ⟨R,inferInstance,h.target,inferInstance,Y,i,h.injective,h.equivariant,h.birational,
      h.integral,fun F d => ⟨(hg F d).choose⟩⟩
  intro h
  obtain ⟨R,_,_,Y,i,_,hn,hg⟩ := DefectGood.common_normalization red
    ((DefectGood.cone_good_iff_indep red).mp h)
  exact ⟨R,inferInstance,inferInstance,Y,i,hn.cone,hg.good⟩

end Closed

theorem absolute_of_contraction (red : G.Reductive) (hc : A1Contractible K G.Involutions) :
    Ground.Absolute red :=
  of_contraction (red.extendField (AlgebraicClosure K)) (Ground.geometric_contraction red hc)

end
end PhaseTwo.Criteria

namespace PhaseTwo
open CharTwo CharTwo.AffineGroup
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Lines
open CharTwo.PhaseTwo.AC
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem theoremD_field (red : G.Reductive) :
    List.TFAE [Ground.Absolute red, AbstractVarietyIso K G,
      StableAbstractVarietyIso K G, A1Contractible K G.Involutions,
      ∃! ψ, Ground.GeometricIntegration red (AlgebraicClosure K) ψ] := by
  tfae_have 1 → 2 := Ground.iso_of_absolute red
  tfae_have 2 → 3 := abstractVarietyIso_implies_stable G
  tfae_have 3 → 4 := stableAbstractVarietyIso_implies_a1Contractible G
  tfae_have 4 → 1 := Criteria.absolute_of_contraction red
  tfae_have 1 → 5 := Ground.unique_over_field red
  tfae_have 5 → 2 := fun h => ⟨h.exists.choose⟩
  tfae_finish

variable [IsAlgClosed K]

theorem theoremD (red : G.Reductive) :
    List.TFAE [HasDominantEquivariantRationalMapSymm red, ExpIsVarietyIso red,
      ExpActsTriviallyOnKerAd red, TypeACEtaleCover red, ConeOrNormHasGoodFiltration red,
      AbstractVarietyIso K G, StableAbstractVarietyIso K G, A1Contractible K G.Involutions,
      Criteria.GoodNormalization red, ∃ x, DenseConeOrbit red x ∧ FixesKernelAt red x] := by
  tfae_have 1 ↔ 4 := (Criteria.first_five red).out 1 4
  tfae_have 2 ↔ 4 := (Criteria.first_five red).out 2 4
  tfae_have 3 ↔ 4 := (Criteria.first_five red).out 3 4
  tfae_have 5 ↔ 4 := (Criteria.first_five red).out 5 4
  tfae_have 2 → 6 := fun ⟨e,_⟩ => ⟨e⟩
  tfae_have 6 → 7 := abstractVarietyIso_implies_stable G
  tfae_have 7 → 8 := stableAbstractVarietyIso_implies_a1Contractible G
  tfae_have 8 → 4 := Criteria.of_contraction red
  tfae_have 9 ↔ 5 := Criteria.normalized_iff red
  tfae_have 10 ↔ 4 := (Criteria.first_five red).out 6 4
  tfae_finish

theorem theoremD_integration (red : G.Reductive) :
    (∃! f : Null G → {g : G.Point K // g^2 = 1}, Rep.IntegrationEquivariant f ∧ Rep.IntegratesGroups f) ∧
    Rep.IntegrationEquivariant (expPoint red) ∧ Rep.IntegratesGroups (expPoint red) ∧
    Function.Bijective (expPoint red) ∧
    (∀ (x : Null G) (a : G.FirstExt),
      involutionEval (expPoint red x).val (expPoint red x).property
        (red.tateEvaluation (splitting red a)).val = coneEval x.val x.property (red.extEvaluation a).val) ∧
    (∀ x : Null G, (coneEval x.val x.property).comp (Criteria.after_exp red) =
      (involutionEval (expPoint red x).val (expPoint red x).property).comp
        (Relative.pull K G.Involutions)) ∧
    (∀ y : {g : G.Point K // g^2 = 1},
      (involutionEval y.val y.property).comp (Criteria.after_psi red) =
      (coneEval (psiPoint red y).val (psiPoint red y).property).comp (Relative.pull K G.Cone)) := by
  refine ⟨Rep.unique_integration red,expPoint_equivariant red,Rep.canonical_integrates red,
    (expEquiv red).bijective,?_,Criteria.frobenius_exp red,Criteria.frobenius_psi red⟩
  intro x a
  rw [splitting_closed]
  exact expPoint_pullback_eq_splitting red x a

end
end PhaseTwo
