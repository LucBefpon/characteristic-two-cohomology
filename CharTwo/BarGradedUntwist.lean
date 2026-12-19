import CharTwo.BarGradedExt
import CharTwo.ComparisonActions
import CharTwo.RationalUntwist

/-!
# Frobenius and inverse scalar twist on the order sum

Vanishing of every infinitesimal operator follows directly on representatives
from the Tate action. In particular the height operation can be applied to the
inverse twist of the order sum itself.
-/

noncomputable section

namespace CharTwo.AffineGroup

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

theorem OrderInduced.lie_zero {X : G.AlgebraAction G.OrderSum} (h : G.OrderInduced X)
    (v : G.lie) (z : G.OrderSum) : X.rep.action v.val z = 0 := by
  induction z using G.orderSum_induction with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add,hx,hy,add_zero]
  | hom q x hx =>
    obtain ⟨hu,he⟩ := h q x (G.orderSpace_mem.mpr hx) v.val
    refine he.trans ((G.orderTerm_zero_iff _ _ _).mpr ?_)
    rw [show G.tateAction.rep.action v.val x = 0 from G.tate_deriv_zero v x]
    exact Ideal.zero_mem _

variable [CharP K 2] [Algebra.FiniteType K A]

theorem OrderInduced.factors {X : G.AlgebraAction G.OrderSum} (h : G.OrderInduced X)
    (s : G.Smooth) : Representation.FactorsFrobenius X.rep :=
  (Representation.factors_iff_lie _ s).mpr (fun z v => h.lie_zero v z)

theorem OrderInduced.frobenius {X : G.AlgebraAction G.OrderSum} (h : G.OrderInduced X)
    (s : G.Smooth) :
    ∃! Y : G.frobeniusTwist.AlgebraAction G.OrderSum,
      X.Over Y G.relativeFrobenius (AlgHom.id K G.OrderSum) :=
  (X.frobenius_factor_iff s).mp (h.factors s)

namespace Reductive

variable (h : G.Reductive)

def orderAction : G.AlgebraAction G.OrderSum :=
  h.comparisonActions.graded.alongEquiv G.orderSumEquiv

theorem orderAction_induced : G.OrderInduced h.orderAction :=
  h.comparisonActions.induced.direct

theorem orderAction_unique {X : G.AlgebraAction G.OrderSum} (hX : G.OrderInduced X) :
    X = h.orderAction :=
  AlgebraAction.equal_of_coaction (hX.unique h.orderAction_induced)

variable [IsAlgClosed K]

def orderUntwist : G.AlgebraAction (Untwist K G.OrderSum) :=
  h.orderAction.untwist h.smooth (h.orderAction_induced.factors h.smooth)

theorem untwistOrderSymbol :
    RationalIso h.orderUntwist (G.extUntwist h.smooth) (Untwist.equiv h.orderSumSymbol) :=
  (h.orderSumSymbol_equivariant h.orderAction_induced).untwist h.smooth _ _

omit [IsAlgClosed K] in
theorem untwistOrderSymbol_degree (q : ℕ) (x : Untwist K G.OrderSum) :
    Untwist.equiv h.orderSumSymbol x ∈ Untwist.sub (G.FirstExtq q) ↔
      x ∈ Untwist.sub (G.orderSummand q) :=
  Untwist.equiv_sub (h.orderSumSymbol_degree q) x

end Reductive
end CharTwo.AffineGroup
