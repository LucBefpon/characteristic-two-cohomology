import CharTwo.BarGradedOrder

/-!
# The order Rees quotient as the sum over all integer orders

The map on nonnegative summands is the existing single-degree identification.
-/

noncomputable section

open scoped DirectSum
open CharTwo.Symbol

namespace CharTwo.AffineGroup

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

instance orderQuotientRing : DirectSum.GCommRing G.orderQuotient :=
  G.orderPieces.gradedRing

instance orderQuotientCommSemiring : DirectSum.GCommSemiring G.orderQuotient :=
  G.orderQuotientRing.toGCommSemiring

instance orderQuotientAlgebra : DirectSum.GAlgebra K G.orderQuotient :=
  G.orderPieces.gradedAlgebra

abbrev OrderSum := ⨁ i : ℤ, G.orderQuotient i

instance orderSumRing : CommRing G.OrderSum := DirectSum.commRing G.orderQuotient

def orderSumEquiv : G.OrderSum ≃ₐ[K] G.GrT := G.orderPieces.equiv

theorem orderSumEquiv_of (i : ℤ) (x : G.orderQuotient i) :
    G.orderSumEquiv (DirectSum.of G.orderQuotient i x) = G.orderInto i x :=
  G.orderPieces.equiv_of i x

def orderTerm (i : ℤ) (x : G.T) (hx : x ∈ G.orderAt i) : G.OrderSum :=
  DirectSum.of G.orderQuotient i (G.orderClass i x hx)

theorem orderSumEquiv_term (i : ℤ) (x : G.T) (hx : x ∈ G.orderAt i) :
    G.orderSumEquiv (G.orderTerm i x hx) = G.orderInto i (G.orderClass i x hx) :=
  G.orderSumEquiv_of i _

theorem orderSumEquiv_nat (q : ℕ) (x : G.T) (hx : x ∈ G.F q) :
    G.orderSumEquiv (G.orderTerm q x (G.orderSpace_mem.mpr hx)) = term G.F q x hx :=
  G.orderSumEquiv_term q _ _

theorem orderTerm_zero_iff (i : ℤ) (x : G.T) (hx : x ∈ G.orderAt i) :
    G.orderTerm i x hx = 0 ↔ x ∈ G.orderAt (i+1) := by
  rw [← G.orderSumEquiv.injective.eq_iff, G.orderSumEquiv_term, map_zero,
    ← (G.orderClass_zero_iff i x hx), ← (G.orderInto_injective i).eq_iff, map_zero]

theorem orderTerm_negative {i : ℤ} (h : i < 0) (x : G.T) (hx : x ∈ G.orderAt i) :
    G.orderTerm i x hx = 0 := by
  apply G.orderSumEquiv.injective
  rw [G.orderSumEquiv_term, G.orderInto_negative h, map_zero]

theorem orderTerm_mul {i j : ℤ} {x y : G.T} (hx : x ∈ G.orderAt i) (hy : y ∈ G.orderAt j) :
    G.orderTerm i x hx * G.orderTerm j y hy = G.orderTerm (i+j) (x*y) (G.orderMul_mem hx hy) := by
  apply G.orderSumEquiv.injective
  rw [map_mul, G.orderSumEquiv_term, G.orderSumEquiv_term, G.orderSumEquiv_term,
    G.orderInto_multiply]

theorem orderTerm_one : G.orderTerm 0 1 G.orderUnit_mem = 1 := by
  apply G.orderSumEquiv.injective
  rw [G.orderSumEquiv_term, map_one]
  exact term_one G.F ((G.orderSpace_mem (q := 0)).mp G.orderUnit_mem)

def orderSummand (i : ℤ) : Submodule K G.OrderSum :=
  LinearMap.range (DirectSum.lof K ℤ G.orderQuotient i)

theorem orderSummand_negative {i : ℤ} (h : i < 0) : G.orderSummand i = ⊥ := by
  have := G.orderQuotient_negative h
  refine le_bot_iff.mp ?_
  rintro z ⟨x,rfl⟩
  rw [Subsingleton.elim x 0, map_zero]
  exact Submodule.zero_mem _

theorem orderTerm_mem (i : ℤ) (x : G.T) (hx : x ∈ G.orderAt i) :
    G.orderTerm i x hx ∈ G.orderSummand i := ⟨_,rfl⟩

theorem orderSumEquiv_grade (q : ℕ) (z : G.OrderSum) :
    G.orderSumEquiv z ∈ grade K G.F q ↔ z ∈ G.orderSummand q := by
  rw [← G.orderInto_range]
  exact G.orderPieces.equiv_range q z

theorem orderSumEquiv_component (i : ℤ) (z : G.OrderSum) :
    G.orderProject i (G.orderSumEquiv z) =
      G.orderInto i (DirectSum.component K ℤ G.orderQuotient i z) :=
  G.orderPieces.equiv_component i z

@[elab_as_elim] theorem orderSum_induction {P : G.OrderSum → Prop} (z : G.OrderSum)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (hom : ∀ (q : ℕ) x hx, P (G.orderTerm q x (G.orderSpace_mem.mpr hx))) : P z := by
  obtain ⟨z,rfl⟩ := G.orderSumEquiv.symm.surjective z
  induction z using gr_induction G.F with
  | zero => rwa [map_zero]
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | hom q x hx =>
    rw [← G.orderSumEquiv_nat, AlgEquiv.symm_apply_apply]
    exact hom q x hx

end CharTwo.AffineGroup
