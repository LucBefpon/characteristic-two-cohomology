import PhaseTwo.ABFamilyDef
import PhaseTwo.ABFamilyError

/-! # The order filtration and simultaneous tests on the coefficients -/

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

omit [CharP K 2] in
theorem mul_mapped {R T : Type} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    (i : R →ₐ[K] T) {I J H : Ideal R}
    (hm : I * J ≤ H) {x y : T} (hx : x ∈ I.map i) (hy : y ∈ J.map i) :
    x*y ∈ H.map i := by
  apply Ideal.map_mono (f := i) hm
  rw [Ideal.map_mul i I J]
  exact Ideal.mul_mem_mul hx hy

omit [CharP K 2] in
theorem mul_extended {R : Type} [CommRing R] [Algebra K R]
    {I J H : Ideal R} (hm : I * J ≤ H) {x y : S ⊗[K] R}
    (hx : x ∈ I.map (includeRight (R := K) (A := S)))
    (hy : y ∈ J.map (includeRight (R := K) (A := S))) :
    x*y ∈ H.map (includeRight (R := K) (A := S)) :=
  mul_mapped (includeRight : R →ₐ[K] S ⊗[K] R) hm hx hy

omit [CharP K 2] [Algebra.FiniteType K A] in
set_option maxHeartbeats 140000 in
theorem order_mul {p q n : ℕ} (hle : n ≤ p + q) {x y : S ⊗[K] G.T}
    (hx : x ∈ order G S p) (hy : y ∈ order G S q) : x*y ∈ order G S n := by
  exact mul_extended (K := K) (S := S) (R := G.T) (I := G.F p) (J := G.F q) (H := G.F n)
    ((G.F_mul p q).trans (Symbol.Filtration.down (W := G.F) hle)) (x := x) (y := y) hx hy

/-- A family lifting any choice of representatives lifts every choice. -/
theorem Lifts.any (h : Lifts red f) {q : ℕ} {x : G.FirstExt} (hx : x ∈ G.FirstExtq q)
    (b : G.T) (hb : b ∈ G.orderAt (q : ℤ))
    (e : red.orderSumSymbol (G.orderTerm q b hb) = x) :
    f (1 ⊗ₜ[K] x) - 1 ⊗ₜ[K] b ∈ order G S (q+1) := by
  obtain ⟨a, ha, ea, hfa⟩ := h q x hx
  have hba := order_difference red hb ha (e.trans ea.symm)
  have hi : ((1 : S) ⊗ₜ[K] (b-a)) ∈ order G S (q+1) :=
    Ideal.mem_map_of_mem _ hba
  rw [TensorProduct.tmul_sub] at hi
  rw [← sub_sub_sub_cancel_right _ _ ((1 : S) ⊗ₜ[K] a)]
  exact (order G S (q+1)).sub_mem hfa hi

theorem lifts_iff :
    Lifts red f ↔ ∀ q, ∀ x ∈ G.FirstExtq q, delta (splitting red) f x ∈ order G S (q+1) := by
  constructor
  · intro h q x hx
    exact h.any hx _ ((G.orderAt_nat q).symm ▸ (splitting_spec red).mem_F hx)
      ((splitting_spec red).symbol_apply hx)
  · intro h q x hx
    exact ⟨splitting red x, (G.orderAt_nat q).symm ▸ (splitting_spec red).mem_F hx,
      (splitting_spec red).symbol_apply hx, h q x hx⟩

theorem raises_iff (m : ℕ) :
    (∀ u, Raises (coeff (splitting red) f u) m) ↔
      ∀ q, ∀ x ∈ G.FirstExtq q, delta (splitting red) f x ∈ order G S (q+m) := by
  constructor
  · intro h q x hx
    apply (mem_iff _ _).mpr
    intro u
    rw [← coeff_apply, (splitting_spec red).mem_F_iff]
    exact h u q x hx
  · intro h u q x hx
    rw [← (splitting_spec red).mem_F_iff, coeff_apply]
    exact (mem_iff _ _).mp (h q x hx) u

end
end PhaseTwo.ABFamily
