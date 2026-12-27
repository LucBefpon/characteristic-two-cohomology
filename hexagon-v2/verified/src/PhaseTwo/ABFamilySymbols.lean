import PhaseTwo.ABFamilyOrder
import PhaseTwo.ABFamilyPieces

/-! # Every symbol on the full extended graded pieces -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {S : Type} [CommRing S] [Algebra K S]
open Algebra.TensorProduct
variable {red : G.Reductive} {f : S ⊗[K] G.FirstExt →ₐ[S] S ⊗[K] G.T}

/-- Compare all linear coefficients of the prescribed symbol, on all
elements of the extended homogeneous piece, including sums of tensors. -/
def ExactSymbols (red : G.Reductive)
    (f : S ⊗[K] G.FirstExt →ₐ[S] S ⊗[K] G.T) : Prop :=
  ∀ q, ∀ z ∈ (G.FirstExtq q).baseChange S, ∀ u : S →ₗ[K] K,
    ∃ h : slice u (f z) ∈ G.orderAt (q : ℤ),
      red.orderSumSymbol (G.orderTerm q (slice u (f z)) h) = slice u z

theorem constant_slice (red : G.Reductive) (u : S →ₗ[K] K)
    (x : S ⊗[K] G.FirstExt) :
    slice u (constant red S x) = splitting red (slice u x) :=
  congr_slice (splitting red) u x

theorem symbol_of_difference (red : G.Reductive) {q : ℕ} {x : G.FirstExt}
    (hx : x ∈ G.FirstExtq q) {a : G.T} (ha : a - splitting red x ∈ G.F (q+1)) :
    ∃ h : a ∈ G.orderAt (q : ℤ), red.orderSumSymbol (G.orderTerm q a h) = x := by
  have hφ := (splitting_spec red).mem_F hx
  have h : a ∈ G.F q := by
    rw [← sub_add_cancel a (splitting red x)]
    exact (G.F q).add_mem (Symbol.Filtration.down (W := G.F) (Nat.le_succ q) ha) hφ
  have he := (Symbol.term_eq_iff G.F h hφ).mpr ha
  rw [← G.orderSumEquiv_nat, ← G.orderSumEquiv_nat] at he
  refine ⟨(G.orderAt_nat q).symm ▸ h, ?_⟩
  exact (congrArg red.orderSumSymbol (G.orderSumEquiv.injective he)).trans
    ((splitting_spec red).symbol_apply hx)

theorem Lifts.congruent (h : Lifts red f) (q : ℕ) {z : S ⊗[K] G.FirstExt}
    (hz : z ∈ (G.FirstExtq q).baseChange S) :
    f z - constant red S z ∈ order G S (q+1) := by
  let d := f.toLinearMap - (constant red S).toLinearMap
  suffices (G.FirstExtq q).baseChange S ≤
      ((order G S (q+1)).restrictScalars S).comap d from this hz
  apply Submodule.baseChange_le_iff_le_comap.mpr
  intro x hx
  change f (1 ⊗ₜ[K] x) - constant red S (1 ⊗ₜ[K] x) ∈ order G S (q+1)
  rw [constant_tmul]
  exact (lifts_iff.mp h) q x hx

theorem exact_iff : ExactSymbols red f ↔ Lifts red f := by
  constructor
  · intro h
    apply lifts_iff.mpr
    intro q x hx
    apply (mem_iff _ _).mpr
    intro u
    have hz := Submodule.tmul_mem_baseChange_of_mem (1 : S) hx
    obtain ⟨ha, he⟩ := h q _ hz u
    have hu := (piece_iff _ _).mp hz u
    rw [delta_apply, map_sub, ← constant_tmul, constant_slice]
    exact order_difference red ha
      ((G.orderAt_nat q).symm ▸ (splitting_spec red).mem_F hu)
      (he.trans ((splitting_spec red).symbol_apply hu).symm)
  · intro h q z hz u
    have ht := (mem_iff _ _).mp (h.congruent q hz) u
    rw [map_sub, constant_slice] at ht
    exact symbol_of_difference red ((piece_iff _ _).mp hz u) ht

end
end PhaseTwo.ABFamily
