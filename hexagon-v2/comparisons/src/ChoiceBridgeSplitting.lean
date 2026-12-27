import RatTheoremA
import PhaseTwo.ManuscriptAB

/-!
The derived sum already has a cup product, restriction and order symbol.
Use the order term of the Tate filtration to test an arbitrary candidate
lift, then compare that test with the self-extension formulation of A.
-/

noncomputable section
namespace CharTwo.RatCoh.First.ChoiceBridge
open AffineGroup Symbol Frontier.Tate
open CharTwo.Extension.ConstantRees
open scoped DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {G : AffineGroup K A} {L : AffineGroup K B}
attribute [local instance] finite_first finite_dist

/-- Bundle the existing direct sum of restriction maps, keeping its function. -/
def restriction (π : L.Hom G) : Total G →ₐ[K] Total L where
  toFun := pull G π
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    apply (algebraComparison L).injective
    rw [algebraComparison_pull, map_one, map_one, map_one]
  map_mul' x y := by
    apply (algebraComparison L).injective
    rw [algebraComparison_pull, map_mul, map_mul, map_mul,
      algebraComparison_pull, algebraComparison_pull]
  commutes' c := by
    apply (algebraComparison L).injective
    rw [algebraComparison_pull, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes]

theorem restriction_summand (π : L.Hom G) (q : ℕ) (x : groups G q) :
    restriction π (summand G q x) = summand L q (restrict π.first q x) :=
  DirectSum.lmap_lof (restrict π.first) q x

theorem restriction_over (π : L.Hom G) : (action L).Over (action G) π (restriction π) := by
  apply AlgebraAction.over_action.mpr
  intro u x
  apply (algebraComparison L).injective
  have he (y : Total G) : algebraComparison L (restriction π y) =
      π.pullExt (algebraComparison G y) := algebraComparison_pull G π y
  exact (AlgebraAction.Equivariant.on_rep (algebraComparison_rational L).forward u _).symm.trans
    ((congrArg (L.extAction.rep.action u) (he x)).trans
      ((AlgebraAction.over_action.mp π.ext_over u _).trans
        ((congrArg π.pullExt (AlgebraAction.Equivariant.on_rep
          (algebraComparison_rational G).forward (π.dual u) x)).trans (he _).symm)))

/-- The formula uses the original derived symbol and actual degree submodules. -/
def Lifts (h : G.Reductive) (s : Total G ≃ₐ[K] G.T) : Prop :=
  RationalIso (action G) G.tateAction s ∧
    ∀ (q : ℕ) (x : Total G), x ∈ LinearMap.range (summand G q) →
      ∃ hx : s x ∈ G.F q,
        symbol h (G.orderTerm (q : ℤ) (s x) ((G.orderAt_nat q).symm ▸ hx)) = x

theorem lifts_iff (h : G.Reductive) (s : Total G ≃ₐ[K] G.T) :
    Lifts h s ↔ IsSplitting G h ((algebraComparison G).symm.trans s) := by
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_), ?_⟩
    · intro u y
      exact (AlgebraAction.Equivariant.on_rep hr.forward u ((algebraComparison G).symm y)).trans
        (congrArg s (AlgebraAction.Equivariant.on_rep (algebraComparison_rational G).backward u y))
    intro q y hy
    obtain ⟨x, rfl⟩ := (algebraComparison G).surjective y
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    obtain ⟨hx, he⟩ := hs q x ((algebraComparison_degree G q x).mp hy)
    exact ⟨hx, (algebraComparison G).symm.injective
      (he.trans ((algebraComparison G).symm_apply_apply x).symm)⟩
  · intro hs
    have he (x : Total G) : ((algebraComparison G).symm.trans s) (algebraComparison G x) = s x :=
      congrArg s ((algebraComparison G).symm_apply_apply x)
    refine ⟨rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_), ?_⟩
    · intro u x
      change G.tateAction.rep.action u (s x) = s ((action G).rep.action u x)
      rw [← he, ← he ((action G).rep.action u x)]
      exact (AlgebraAction.Equivariant.on_rep hs.equivariant.forward u (algebraComparison G x)).trans
        (congrArg ((algebraComparison G).symm.trans s)
          (AlgebraAction.Equivariant.on_rep (algebraComparison_rational G).forward u x))
    intro q x hx
    have ho := hs.lifts q (algebraComparison G x) ((algebraComparison_degree G q x).mpr hx)
    rw [he] at ho
    obtain ⟨hm, ho⟩ := ho
    exact ⟨hm, (congrArg (algebraComparison G).symm ho).trans
      ((algebraComparison G).symm_apply_apply x)⟩

def splitting (h : G.Reductive) : Total G ≃ₐ[K] G.T :=
  (algebraComparison G).trans (PhaseTwo.splitting h)

theorem splitting_iff (h : G.Reductive) (s : Total G ≃ₐ[K] G.T) :
    Lifts h s ↔ s = splitting h := by
  rw [lifts_iff]
  have he : (algebraComparison G).symm.trans (splitting h) = PhaseTwo.splitting h :=
    AlgEquiv.ext fun x => congrArg (PhaseTwo.splitting h) ((algebraComparison G).apply_symm_apply x)
  constructor
  · intro hs
    have hu := (PhaseTwo.theoremA_splitting h).unique hs (PhaseTwo.splitting_spec h)
    apply AlgEquiv.ext
    intro x
    exact (congrArg s ((algebraComparison G).symm_apply_apply x)).symm.trans
      (DFunLike.congr_fun hu (algebraComparison G x))
  · rintro rfl
    rw [he]
    exact PhaseTwo.splitting_spec h

theorem unique_lift (h : G.Reductive) : ∃! s, Lifts h s :=
  ⟨splitting h, (splitting_iff h _).mpr rfl, fun s => (splitting_iff h s).mp⟩

theorem central (h : G.Reductive) (k : L.Reductive) (π : L.Hom G) (hπ : CentralIsogeny π)
    (x : Total G) : π.pullT (splitting h x) = splitting k (pull G π x) := by
  rw [splitting, splitting, AlgEquiv.trans_apply, AlgEquiv.trans_apply, algebraComparison_pull]
  exact PhaseTwo.theoremA_central k h π hπ _

theorem levi (h : G.Reductive) (ι : L.Hom G) (hι : PhaseTwo.ABComplement.Geometric ι) :
    ∃ k : L.Reductive, (∀ x, ι.pullT (splitting h x) = splitting k (pull G ι x)) ∧
      Function.Surjective (pull G ι) ∧ Function.Surjective ι.pullT ∧
      ∀ q, Function.Surjective (restrict ι.first q) := by
  obtain ⟨k, hk⟩ := (PhaseTwo.Manuscript.geometric_levi h).mp hι
  obtain ⟨hs, he, ht, -, him, -⟩ := PhaseTwo.theoremA_levi k h ι hk
  refine ⟨k, ?_, ?_, ht, ?_⟩
  · intro x
    rw [splitting, splitting, AlgEquiv.trans_apply, AlgEquiv.trans_apply, algebraComparison_pull]
    exact hs _
  · intro y
    obtain ⟨x, hx⟩ := he (algebraComparison L y)
    refine ⟨(algebraComparison G).symm x, (algebraComparison L).injective ?_⟩
    rw [algebraComparison_pull, AlgEquiv.apply_symm_apply, hx]
  intro q y
  have hy := (him q).1.ge (comparison L q y).property
  obtain ⟨x, hx, hxy⟩ := hy
  obtain ⟨w, hw⟩ := (comparison G q).surjective ⟨x, hx⟩
  refine ⟨w, (comparison L q).injective (Subtype.ext ?_)⟩
  rw [← comparison_restrict, hw]
  exact hxy

/-- The equivariant map in the paragraph after Theorem A factors uniquely
through the same derived restriction. Degree preservation is a conclusion. -/
theorem levi_factor (h : G.Reductive) (ι : L.Hom G) (hι : PhaseTwo.ABComplement.Geometric ι)
    (f : Total G →ₐ[K] Total L) (hf : (action L).Over (action G) ι f) :
    ∃! φ : Total L →ₐ[K] Total L, (action L).Equivariant (action L) φ ∧
      (∀ q, ∀ x ∈ LinearMap.range (summand L q), φ x ∈ LinearMap.range (summand L q)) ∧
      f = φ.comp (restriction ι) := by
  let f' := (algebraComparison L).toAlgHom.comp (f.comp (algebraComparison G).symm.toAlgHom)
  have hf' : L.extAction.Over G.extAction ι f' := by
    apply AlgebraAction.over_action.mpr
    intro u y
    exact (AlgebraAction.Equivariant.on_rep (algebraComparison_rational L).forward u _).trans
      (congrArg (algebraComparison L) ((AlgebraAction.over_action.mp hf u _).trans
        (congrArg f (AlgebraAction.Equivariant.on_rep (algebraComparison_rational G).backward
          (ι.dual u) y))))
  obtain ⟨-, -, -, -, fac⟩ := (PhaseTwo.Manuscript.theoremA.{0} K).levi h ι hι
  obtain ⟨ψ, ⟨hψ, hd, he⟩, -⟩ := fac f' hf'
  let φ := (algebraComparison L).symm.toAlgHom.comp (ψ.comp (algebraComparison L).toAlgHom)
  have hv (x : Total L) : algebraComparison L (φ x) = ψ (algebraComparison L x) :=
    (algebraComparison L).apply_symm_apply _
  have hφ : f = φ.comp (restriction ι) := by
    apply AlgHom.ext
    intro x
    apply (algebraComparison L).injective
    rw [AlgHom.comp_apply, hv]
    have hb : algebraComparison L (restriction ι x) = ι.pullExt (algebraComparison G x) :=
      algebraComparison_pull G ι x
    rw [hb]
    have hy := DFunLike.congr_fun he (algebraComparison G x)
    change algebraComparison L (f ((algebraComparison G).symm (algebraComparison G x))) = _ at hy
    rw [AlgEquiv.symm_apply_apply] at hy
    exact hy
  refine ⟨φ, ⟨AlgebraAction.equivariant_action.mpr ?_, ?_, hφ⟩, ?_⟩
  · intro u x
    exact (AlgebraAction.Equivariant.on_rep (algebraComparison_rational L).backward u _).trans
      (congrArg (algebraComparison L).symm ((AlgebraAction.Equivariant.on_rep hψ u _).trans
        (congrArg ψ (AlgebraAction.Equivariant.on_rep (algebraComparison_rational L).forward u x))))
  · intro q x hx
    apply (algebraComparison_degree L q _).mp
    rw [hv]
    exact hd q _ ((algebraComparison_degree L q x).mpr hx)
  rintro θ ⟨-, -, hθ⟩
  obtain ⟨-, -, onto, -⟩ := levi h ι hι
  apply AlgHom.ext
  intro y
  obtain ⟨z, rfl⟩ := onto y
  exact DFunLike.congr_fun (hθ.symm.trans hφ) z

#print axioms restriction_summand
#print axioms restriction_over
#print axioms lifts_iff
#print axioms splitting_iff
#print axioms unique_lift
#print axioms central
#print axioms levi
#print axioms levi_factor

end CharTwo.RatCoh.First.ChoiceBridge
end
