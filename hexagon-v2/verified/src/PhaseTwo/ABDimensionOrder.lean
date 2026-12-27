import PhaseTwo.ABDimensionDegree

/-! # The actual order quotients of the Tate algebra -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {E : Type} [Field E] [Algebra K E]


open CharTwo.Symbol

/-- Vanishing to order at least q+1 as a subspace of vanishing to order at least q. -/
abbrev higherOrder (G : AffineGroup K A) (q : ℕ) :=
  ((G.F (q+1)).restrictScalars K).comap ((G.F q).restrictScalars K).subtype

abbrev orderPiece (G : AffineGroup K A) (q : ℕ) :=
  ((G.F q).restrictScalars K) ⧸ higherOrder G q

def symbol (red : G.Reductive) (q : ℕ) :
    ((G.F q).restrictScalars K) →ₗ[K] G.FirstExtq q where
  toFun x := ⟨red.extSymbol (term G.F q x.val x.property), (red.extSymbol_degree q _).mpr
    ((mem_grade K G.F).mpr ⟨_,x.property,rfl⟩)⟩
  map_add' x y := by
    apply Subtype.ext
    exact (congrArg red.extSymbol (term_add G.F x.property y.property).symm).trans
      (map_add _ _ _)
  map_smul' c x := by
    apply Subtype.ext
    exact (congrArg red.extSymbol (term_smul x.property c
      (((G.F q).restrictScalars K).smul_mem c x.property)).symm).trans (map_smul _ _ _)

theorem symbol_surjective (red : G.Reductive) (q : ℕ) : Function.Surjective (symbol red q) := by
  intro x
  obtain ⟨y,hy⟩ := red.extSymbol.surjective x.val
  obtain ⟨a,ha,rfl⟩ := (mem_grade K G.F).mp ((red.extSymbol_degree q y).mp (hy.symm ▸ x.property))
  exact ⟨⟨a,ha⟩,Subtype.ext hy⟩

theorem symbol_kernel (red : G.Reductive) (q : ℕ) :
    (symbol red q).ker = higherOrder G q := by
  ext x
  rw [LinearMap.mem_ker,Subtype.ext_iff]
  change red.extSymbol (term G.F q x.val x.property) = 0 ↔ x.val ∈ G.F (q+1)
  rw [map_eq_zero_iff _ red.extSymbol.injective]
  exact term_eq_zero_iff G.F (show x.val ∈ G.F q from x.property)

/-- Identification of the original order quotient with q-th self-Ext. -/
def orderEquiv (red : G.Reductive) (q : ℕ) : orderPiece G q ≃ₗ[K] G.FirstExtq q :=
  (Submodule.quotEquivOfEq _ _ (symbol_kernel red q).symm).trans
    ((symbol red q).quotKerEquivOfSurjective (symbol_surjective red q))

theorem order_finite (red : G.Reductive) (q : ℕ) : Module.Finite K (orderPiece G q) := by
  let := finite_degree red q
  exact Module.Finite.equiv (orderEquiv red q).symm

end
end PhaseTwo.ABDimension
