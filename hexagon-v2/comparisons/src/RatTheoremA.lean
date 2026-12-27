import RatAction
import RatDeltaProduct
import CharTwo.DirectA

/-!
# The rational cohomology comparison in Theorem A

Use the literal Maps of DirectComparison, as in Direct.AOver. The
geometric inputs here are the released theorems. The cohomology ring
on this side has the derived fixed vectors as its homogeneous groups.
-/

noncomputable section
namespace CharTwo.RatCoh.First
open AffineGroup Symbol Frontier.Tate
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {G : AffineGroup K A} {L : AffineGroup K B}
attribute [local instance] finite_first finite_dist

/-- The polynomial comparison of Lemma 4.1 on derived fixed vectors. -/
def polynomial (G : AffineGroup K A) : Total G ≃ₐ[K] G.polyD.H :=
  (algebraComparison G).trans G.extComparison

theorem polynomial_degree (G : AffineGroup K A) (q : ℕ) (x : Total G) :
    polynomial G x ∈ G.polyD.piece (MvPolynomial.homogeneousSubmodule G.Index K q) ↔
      x ∈ LinearMap.range (summand G q) := by
  rw [← G.extComparison_degree, ← algebraComparison_degree]
  exact ⟨fun ⟨y, hy, e⟩ => G.extComparison.injective e ▸ hy, fun h => ⟨_, h, rfl⟩⟩

/-- The signless connecting-map test in the actual external direct sum. -/
theorem summand_connecting (G : AffineGroup K A) {p q : ℕ} (x : groups G q)
    (w : groups G p) (y : groups G (p+q)) :
    (Delta.invZero G.firstGroup).ByConnecting p w q (unitRep G.firstGroup) x y ↔
      (summand G (p+q) y : Total G) = summand G q x * summand G p w := by
  have a := algebraComparison_apply G (p+q) y
  have b := (map_mul (algebraComparison G) (summand G q x) (summand G p w)).trans
    (congrArg₂ (· * ·) (algebraComparison_apply G q x) (algebraComparison_apply G p w))
  exact (comparison_connecting G x w y).trans
    ⟨fun e => (algebraComparison G).injective (a.trans (e.trans b.symm)),
     fun e => a.symm.trans ((congrArg (algebraComparison G) e).trans b)⟩

variable (h : G.Reductive) (k : L.Reductive) (φ : L.Hom G)

def evaluation : Total G ≃ₐ[K] (G.coneAction h.smooth).firstInvariants :=
  (algebraComparison G).trans (Direct.maps h).cup

def symbol : G.OrderSum ≃ₐ[K] Total G :=
  (Direct.maps h).symbol.trans (algebraComparison G).symm

theorem evaluation_cycle (z : G.polyD.cycles) :
    (evaluation h ((polynomial G).symm (G.polyD.cls z))).val = G.polyD.restrict z.val := by
  change ((Direct.maps h).cup (algebraComparison G ((algebraComparison G).symm
    (G.extComparison.symm (G.polyD.cls z))))).val = _
  rw [AlgEquiv.apply_symm_apply]
  exact (Direct.maps h).cycle z

theorem symbol_initial (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    polynomial G (symbol h (G.orderRepresentative a ha)) = G.polyD.cls (G.initialCycle h.smooth a ha) := by
  rw [polynomial, symbol, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  exact (Direct.maps h).initial q a ha

theorem evaluation_degree (q : ℕ) (x : Total G) :
    (evaluation h x).val ∈ G.coneDegree q ↔ x ∈ LinearMap.range (summand G q) :=
  (((Direct.comparison h).comparison (Direct.maps h)).polynomial q _).trans
    (algebraComparison_degree G q x)

theorem symbol_degree (q : ℕ) (x : G.OrderSum) :
    symbol h x ∈ LinearMap.range (summand G q) ↔ x ∈ G.orderSummand q := by
  rw [← algebraComparison_degree, symbol, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  exact ((Direct.comparison h).comparison (Direct.maps h)).order q x

theorem evaluation_natural (x : Total G) :
    evaluation k (pull G φ x) = φ.pullNFirst k.smooth h.smooth (evaluation h x) := by
  rw [evaluation, AlgEquiv.trans_apply, algebraComparison_pull]
  exact (Direct.natural k h φ (Direct.maps k) (Direct.maps h)).cup (algebraComparison G x)

theorem symbol_natural (x : G.OrderSum) :
    symbol k (φ.pullOrderSum x) = pull G φ (symbol h x) := by
  apply (algebraComparison L).injective
  rw [algebraComparison_pull, symbol, symbol, AlgEquiv.trans_apply,
    AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact (Direct.natural k h φ (Direct.maps k) (Direct.maps h)).symbol x

theorem evaluation_rational :
    ∃ X : G.AlgebraAction (G.coneAction h.smooth).firstInvariants,
      X.Equivariant (G.coneAction h.smooth) (G.coneAction h.smooth).firstInvariants.val ∧
      RationalIso (action G) X (evaluation h) := by
  obtain ⟨X, hx, he⟩ := ((Direct.comparison h).comparison (Direct.maps h)).cup
  refine ⟨X, hx, rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_)⟩
  intro u x
  exact (AlgebraAction.Equivariant.on_rep he.forward u (algebraComparison G x)).trans
    (congrArg (Direct.maps h).cup
      (AlgebraAction.Equivariant.on_rep (algebraComparison_rational G).forward u x))

theorem symbol_rational :
    ∃ X : G.AlgebraAction G.OrderSum, G.OrderInduced X ∧ RationalIso X (action G) (symbol h) := by
  obtain ⟨X, ⟨hx, he, _⟩, _⟩ := ((Direct.comparison h).comparison (Direct.maps h)).symbol
  refine ⟨X, hx, rationalIso_of_equivariant (AlgebraAction.equivariant_action.mpr ?_)⟩
  intro u x
  exact (AlgebraAction.Equivariant.on_rep (algebraComparison_rational G).backward
    u ((Direct.maps h).symbol x)).trans
      (congrArg (algebraComparison G).symm (AlgebraAction.Equivariant.on_rep he.forward u x))

end CharTwo.RatCoh.First

#print axioms CharTwo.RatCoh.First.summand_connecting
#print axioms CharTwo.RatCoh.First.polynomial_degree
#print axioms CharTwo.RatCoh.First.evaluation_cycle
#print axioms CharTwo.RatCoh.First.evaluation_degree
#print axioms CharTwo.RatCoh.First.evaluation_rational
#print axioms CharTwo.RatCoh.First.evaluation_natural
#print axioms CharTwo.RatCoh.First.symbol_initial
#print axioms CharTwo.RatCoh.First.symbol_degree
#print axioms CharTwo.RatCoh.First.symbol_rational
#print axioms CharTwo.RatCoh.First.symbol_natural
