import CharTwo.BarGradedInitial
import CharTwo.BarGradedIterated
import CharTwo.BarGradedNaturality

/-!
# The two associated graded algebras as external direct sums

The order comparison is `Reductive.directOrder`. The height comparisons
are `Flag.Data.directTate` and `Flag.Data.directExt` or the corresponding
bar version `Flag.Data.directCup`. The successive passage from order to
height is `Flag.Data.directIterated`.
-/

noncomputable section

open scoped DirectSum
open Frontier.Tate

namespace CharTwo.AffineGroup

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A}

theorem orderSum_type (G : AffineGroup K A) :
    G.OrderSum = ⨁ i : ℤ, G.orderSpace i ⧸ G.higherOrder i := rfl

namespace Flag.Data

variable [Infinite K] {F : G.Flag} (d : F.Data) (X : G.AlgebraAction B)

theorem heightSum_type :
    d.HeightSum X = ⨁ m : ℤ,
      d.W X.rep m ⧸ (d.W X.rep (m-1)).comap (d.W X.rep m).subtype := rfl

theorem sectionSum_type :
    d.SectionSum = ⨁ i : d.Λ, ↥(d.nabla i.val) := rfl

end Flag.Data

namespace Reductive

variable [CharP K 2] [Algebra.FiniteType K A] (h : G.Reductive)

/-- The symbol formula, the integer grading conventions and the rational
actions on the literal order quotients, for the same algebra isomorphism. -/
structure OrderPresentation (e : G.OrderSum ≃ₐ[K] G.FirstExt) : Prop where
  initial : ∀ (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
    G.extComparison (e (G.orderRepresentative a ha)) = G.polyD.cls (G.initialCycle h.smooth a ha)
  degree : ∀ (q : ℕ) (z : G.OrderSum), e z ∈ G.FirstExtq q ↔ z ∈ G.orderSummand q
  negative : ∀ i : ℤ, i < 0 → G.orderSummand i = ⊥
  zero : ∀ x hx, e (G.orderTerm 0 x hx) = algebraMap K G.FirstExt (G.tateCounit x)
  action : ∃! Y : G.AlgebraAction G.OrderSum, G.OrderInduced Y ∧ RationalIso Y G.extAction e ∧
    Representation.QuotientAction G.orderQuotient Y.rep G.tateAction.rep G.orderSpace
      (fun i => (G.higherOrder i).mkQ)

theorem directOrder : ∃! e : G.OrderSum ≃ₐ[K] G.FirstExt, h.OrderPresentation e := by
  refine ⟨h.orderSumSymbol,?_,fun e he => h.orderSumSymbol_unique e he.initial⟩
  refine ⟨h.orderSumSymbol_formula,h.orderSumSymbol_degree,fun _ => G.orderSummand_negative,
    h.orderSumSymbol_constant,h.orderAction,?_,fun _ hY => h.orderAction_unique hY.1⟩
  exact ⟨h.orderAction_induced,h.orderSumSymbol_equivariant h.orderAction_induced,
    h.orderAction_induced.quotients⟩

end Reductive
end CharTwo.AffineGroup
