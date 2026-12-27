import PhaseTwo.ABDimensionLinear

/-! # Scalar extension and dimensions of individual Yoneda degrees -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {E : Type} [Field E] [Algebra K E]


/-- The canonical map on q-th cohomology after arbitrary scalar extension. -/
def extend_degree (G : AffineGroup K A) (E : Type) [Field E] [Algebra K E] [CharP E 2] (q : ℕ) :
    E ⊗[K] (G.FirstExtq q) ≃ₗ[E] (G.extendField E).FirstExtq q :=
  restrict_base (G.extendExt E).toLinearEquiv _ _ (G.extendExt_degree E q)

theorem extend_degree_tmul [CharP E 2] {q : ℕ} (c : E) (x : G.FirstExtq q) :
    (extend_degree G E q (c ⊗ₜ[K] x)).val = c • G.scalarExt E x.val :=
  G.extendExt_tmul E c x.val

theorem finrank_degree (G : AffineGroup K A) (E : Type) [Field E] [Algebra K E]
    [CharP E 2] (q : ℕ) :
    Module.finrank K (G.FirstExtq q) = Module.finrank E ((G.extendField E).FirstExtq q) :=
  finrank_scalar (extend_degree G E q)

omit [Algebra.FiniteType K A] in
/-- Untwisting is used only over the geometric field. -/
theorem finite_of_untwisted [IsAlgClosed K] (U : Submodule K A)
    [Module.Finite K (Untwist.sub U)] : Module.Finite K U := by
  let b := Module.finBasis K (Untwist.sub U)
  exact Module.Finite.of_basis
    (@Module.Basis.mapCoeffs _ K (Untwist.sub U) _ _ _ b K _ U.module (frobeniusEquiv K 2)
      (fun k x => Subtype.ext (Untwist.val_smul k x.val).symm))

theorem finite_degree (red : G.Reductive) (q : ℕ) : Module.Finite K (G.FirstExtq q) := by
  let L := AlgebraicClosure K
  have := ABDegree.finite_piece (red.extendField L) q
  let : Module.Finite L ((G.extendField L).FirstExtq q) :=
    finite_of_untwisted ((G.extendField L).FirstExtq q)
  exact descend_finite (extend_degree G L q)

theorem finrank_geometric (red : G.Reductive) (E : Type) [Field E] [Algebra K E]
    [CharP E 2] [IsAlgClosed E] (q : ℕ) :
    Module.finrank K (G.FirstExtq q) =
      Module.finrank E (Untwist.sub ((G.extendField E).FirstExtq q)) := by
  have := ABDegree.finite_piece (red.extendField E) q
  exact (finrank_degree G E q).trans (Untwist.finrank _).symm

end
end PhaseTwo.ABDimension
