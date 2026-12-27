import CharTwo.DerivedMaps
import CharTwo.FirstModels
import CharTwo.VertexGorensteinComparison

/-!
# The representation and ring properties for the three formula maps

This layer of the comparison uses global and local formulations of
Gorensteinness, the full integer filtration and the actual morphism
to the Frobenius twist.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false

structure NormalGorensteinDomain (K R : Type) [Field K] [CharP K 2] [CommRing R] [Algebra K R] : Prop
    extends RingConclusion K R where
  at_prime : ∀ (P : Ideal R) [P.IsPrime], Gorenstein (Localization.AtPrime P)
  ext : ∃ n : ℕ, ∀ q : ℕ, n < q → ∀ (X : Type) [AddCommGroup X] [Module R X],
    Subsingleton (Canonical.Ext K R X q)

theorem RingConclusion.localized {K R : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    (h : RingConclusion K R) : NormalGorensteinDomain K R :=
  ⟨h,fun P _ => h.gorenstein.atPrime P,((gorenstein_iff_ext K R).mp h.gorenstein).2⟩

namespace AffineGroup
open Symbol Frontier.Tate Bar.Yoneda Bar.Yoneda.Extension
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A}
attribute [local instance] finite_first finite_dist

/-- Graded rational algebra assertions on the specified equivalences.
Equivariance is in both directions and on every test algebra. -/
structure DerivedMaps.Properties {s : G.Smooth} (e : G.DerivedMaps s) : Prop where
  cone_lie : (G.coneAction s).firstInvariants = (G.coneAction s).lieInvariants
  involution_lie : (G.involutionAction s).firstInvariants = (G.involutionAction s).lieInvariants
  cup_rational : ∃ Y : G.AlgebraAction (G.coneAction s).firstInvariants,
    Y.Equivariant (G.coneAction s) (G.coneAction s).firstInvariants.val ∧
      RationalIso G.extAction Y e.cup
  tate_rational : ∃ Y : G.AlgebraAction (G.involutionAction s).firstInvariants,
    Y.Equivariant (G.involutionAction s) (G.involutionAction s).firstInvariants.val ∧
      RationalIso G.tateAction Y e.tate
  symbol_rational : ∃ X : G.AlgebraAction G.GrT,
    G.InducedGrAction X ∧ RationalIso X G.extAction e.symbol
  cup_graded : ∀ q x, (e.cup x).val ∈ G.coneDegree q ↔ x ∈ G.FirstExtq q
  symbol_graded : ∀ q x, e.symbol x ∈ G.FirstExtq q ↔ x ∈ grade K G.F q

theorem Reductive.properties (h : G.Reductive) (e : G.DerivedMaps h.smooth) : e.Properties := by
  rw [h.maps_unique e]
  exact ⟨(G.coneAction h.smooth).first_eq_lie,(G.involutionAction h.smooth).first_eq_lie,
    h.extEvaluation_rational,h.tateEvaluation_rational,h.extSymbol_rational,
    h.extEvaluation_degree,h.extSymbol_degree⟩

/-- Stability, normalization at nonpositive orders, and the literal quotients. -/
structure OrderFiltration (G : AffineGroup K A) : Prop where
  representative : ∀ j x, x ∈ G.orderAt j ↔ ∃ a : fixedRing G.σ.toRingHom,
    a.val ∈ G.m ^ j.toNat ∧ Symbol.cls G.σ.toRingHom a = x
  nonpositive : ∀ j : ℤ, j ≤ 0 → G.orderAt j = ⊤
  negative : ∀ j : ℤ, j < 0 → Subsingleton (G.orderQuotient j)
  antitone : Antitone G.orderAt
  separated : (⨅ j, G.orderAt j) = ⊥
  product : ∀ i j, G.orderAt i * G.orderAt j ≤ G.orderAt (i+j)
  stable : ∀ j x, x ∈ G.orderAt j → ∀ u, G.tateAction.rep.action u x ∈ G.orderAt j

include G in
theorem Reductive.orderFiltration (h : G.Reductive) : G.OrderFiltration :=
  ⟨G.orderAt_mem,fun _ => G.orderAt_nonpos,fun _ => G.orderQuotient_negative,
    G.orderAt_mono,h.orderAt_separated,G.orderAt_mul,fun _ _ => G.tate_filtered h.smooth⟩

/-- The conjugation action on Ext can be read either on derived
endomorphisms at field points or on the normalized complex over
arbitrary test algebras. Both actions factor uniquely through the twist. -/
structure ConjugationActions (G : AffineGroup K A) : Prop where
  restriction : ∀ g : G.Point K, G.extAction.act g = (conjugate g).pullExt
  coefficient : ∀ {ι R : Type} [Fintype ι] (b : Module.Basis ι K G.Aug)
    [CommRing R] [Algebra K R] (g : G.Point R) (u : R →ₗ[K] K) (z : Bar.cycles K G.Aug),
    G.extAction.rep.action (Dual.ofLin G (u.comp g.eval.toLinearMap))
      (G.barExt (Bar.cls K G.Aug z)) = G.barExt (Bar.cls K G.Aug (G.barTestCycle b g u z))
  ext_degree : ∀ q x, x ∈ G.FirstExtq q → ∀ u, G.extAction.rep.action u x ∈ G.FirstExtq q
  ext_factor : ∃! X : G.frobeniusTwist.AlgebraAction G.FirstExt,
    G.extAction.Over X G.relativeFrobenius (AlgHom.id K G.FirstExt)
  tate_factor : ∃! X : G.frobeniusTwist.AlgebraAction G.T,
    G.tateAction.Over X G.relativeFrobenius (AlgHom.id K G.T)

theorem conjugationActions (G : AffineGroup K A) (s : G.Smooth) : G.ConjugationActions := by
  refine ⟨G.ext_action_field,fun b _ _ g u z => G.ext_action_test b g u z,?_,G.extAction_frobenius s,
    (G.relativeFrobenius_actions s).2⟩
  intro q x hx u
  obtain ⟨a,rfl⟩ := G.barExt.surjective x
  rw [G.ext_action,G.barExt_mem_iff]
  exact G.cup_graded s ((G.barExt_mem_iff q a).mp hx) u

end AffineGroup
end
end CharTwo
