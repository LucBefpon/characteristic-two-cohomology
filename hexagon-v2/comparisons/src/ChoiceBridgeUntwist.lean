import ChoiceBridgeSplitting

/-!
Frobenius factorization and the untwisted square on the derived direct sum.
The linear comparisons of degrees and kernels require no closedness.
-/

noncomputable section
namespace CharTwo.RatCoh.First.ChoiceBridge
open AffineGroup Symbol Frontier.Tate
open scoped DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {G : AffineGroup K A} {L : AffineGroup K B}
attribute [local instance] finite_first finite_dist

theorem factors (s : G.Smooth) : Representation.FactorsFrobenius (action G).rep := by
  have h := (G.extAction.frobenius_factor_iff s).mpr (G.extAction_frobenius s)
  apply (Representation.factors_iff_lie _ s).mpr
  intro x v
  apply (algebraComparison G).injective
  rw [map_zero]
  have hv := (Representation.factors_iff_lie _ s).mp h (algebraComparison G x) v
  exact (AlgebraAction.Equivariant.on_rep
    (algebraComparison_rational G).forward v.val x).symm.trans hv

theorem frobenius_action (s : G.Smooth) :
    ∃! X : G.frobeniusTwist.AlgebraAction (Total G),
      (action G).Over X G.relativeFrobenius (AlgHom.id K (Total G)) :=
  ((action G).frobenius_factor_iff s).mp (factors s)

theorem untwisted_degree (q : ℕ) (x : Untwist K (Total G)) :
    Untwist.equiv (algebraComparison G) x ∈ Untwist.sub (G.FirstExtq q) ↔
      x ∈ Untwist.sub (LinearMap.range (summand G q)) :=
  Untwist.equiv_sub (e := algebraComparison G) (algebraComparison_degree G q) x

theorem untwisted_pull (π : L.Hom G) (x : Untwist K (Total G)) :
    Untwist.equiv (algebraComparison L) (Untwist.extend (restriction π) x) =
      Untwist.extend π.pullExt (Untwist.equiv (algebraComparison G) x) :=
  congrArg (Untwist.of K L.FirstExt) (algebraComparison_pull G π x.val)

theorem untwisted_kernel (π : L.Hom G) :
    (LinearMap.ker (Untwist.extend π.pullExt).toLinearMap).comap
      (Untwist.equiv (algebraComparison G)).toLinearMap =
    LinearMap.ker (Untwist.extend (restriction π)).toLinearMap := by
  apply Submodule.ext
  intro x
  change Untwist.extend π.pullExt (Untwist.equiv (algebraComparison G) x) = 0 ↔
    Untwist.extend (restriction π) x = 0
  rw [← untwisted_pull, map_eq_zero_iff _ (Untwist.equiv (algebraComparison L)).injective]

variable [IsAlgClosed K]

abbrev untwistedAction (s : G.Smooth) : G.AlgebraAction (Untwist K (Total G)) :=
  (action G).untwist s (factors s)

theorem untwisted (s : G.Smooth) :
    RationalIso (untwistedAction s) (G.extUntwist s) (Untwist.equiv (algebraComparison G)) :=
  (algebraComparison_rational G).untwist s (factors s)
    ((G.extAction.frobenius_factor_iff s).mpr (G.extAction_frobenius s))

theorem untwisted_restriction (s : G.Smooth) (u : L.Smooth) (π : L.Hom G) :
    (untwistedAction u).Over (untwistedAction s) π (Untwist.extend (restriction π)) :=
  AlgebraAction.Over.untwist (restriction_over π) u s (factors u) (factors s)

theorem untwisted_splitting (h : G.Reductive) :
    RationalIso (untwistedAction h.smooth) (G.tateUntwist h.smooth) (Untwist.equiv (splitting h)) :=
  ((splitting_iff h _).mpr rfl).1.untwist h.smooth (factors h.smooth) (G.tate_factors h.smooth)

#print axioms factors
#print axioms frobenius_action
#print axioms untwisted_degree
#print axioms untwisted_pull
#print axioms untwisted_kernel
#print axioms untwisted
#print axioms untwisted_restriction
#print axioms untwisted_splitting

end CharTwo.RatCoh.First.ChoiceBridge
end
