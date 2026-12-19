import CharTwo.LocalRees
import Mathlib.RingTheory.Filtration

/-!
# Bounded differences of order filtrations

The Noetherian Rees ring controls the order of primitives as well as
the comparison with powers of the maximal ideal. The proof uses a
single increasing chain of ideals indexed by the allowed loss of order.
-/

namespace CharTwo.Local
noncomputable section
open Symbol

variable {R : Type} [CommRing R] (W : ℕ → Ideal R) [Filtration W]
    (U : ℕ → Ideal R) (hU : Antitone U) (hmul : ∀ i j, W i * U j ≤ U (i+j))

/-- All coefficients have order in U within k of their declared order. -/
def loss (k : ℕ) : Ideal (rees W) where
  carrier := {r | ∀ n, r.val.coeff n ∈ U (n-k)}
  zero_mem' := by intro n; simp
  add_mem' := by
    intro r s hr hs n
    change (r.val + s.val).coeff n ∈ _
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (hr n) (hs n)
  smul_mem' := by
    intro r s hs n
    change (r.val * s.val).coeff n ∈ _
    rw [Polynomial.coeff_mul]
    apply sum_mem
    intro p hp
    have he := Finset.mem_antidiagonal.mp hp
    exact hU (show n - k ≤ p.1 + (p.2 - k) by omega)
      (hmul _ _ (Ideal.mul_mem_mul (coeff_mem W r p.1) (hs p.2)))

variable [IsNoetherianRing (rees W)]
include hU hmul in
theorem bounded_loss : ∃ k, ∀ n, W n ⊓ U 0 ≤ U (n-k) := by
  let P : ℕ →o Ideal (rees W) := {
    toFun := loss W U hU hmul
    monotone' := by
      intro i j h r hr n
      exact hU (Nat.sub_le_sub_left h n) (hr n) }
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (rees W) (rees W)) P
  refine ⟨k, ?_⟩
  intro n x hx
  let r := mono W n x hx.1
  have hr : r ∈ P (k+n) := by
    intro j
    change (Polynomial.monomial n x).coeff j ∈ _
    by_cases hj : j = n
    · subst j
      rw [Polynomial.coeff_monomial_same, Nat.sub_eq_zero_of_le (Nat.le_add_left ..)]
      exact hx.2
    · rw [Polynomial.coeff_monomial_of_ne _ hj]
      exact Ideal.zero_mem _
  rw [← hk _ (Nat.le_add_right _ _)] at hr
  have he : (Polynomial.monomial n x).coeff n ∈ U (n-k) := hr n
  rwa [Polynomial.coeff_monomial_same] at he

/-- A uniform multiple of the filtration degree puts the class in
the desired ordinary ideal power. -/
theorem order_to_power : ∃ c : ℕ, ∀ n, W (n*c) ≤ W 1 ^ n := by
  let J n := W 1 * W n
  have hJ : Antitone J := fun _ _ h => Ideal.mul_mono le_rfl (Filtration.down h)
  have h : ∀ i j, W i * J j ≤ J (i+j) := by
    intro i j
    dsimp only [J]
    rw [mul_left_comm]
    exact Ideal.mul_mono le_rfl (Filtration.mul _ _)
  obtain ⟨k, hk⟩ := bounded_loss W J hJ h
  refine ⟨k+1, ?_⟩
  intro n
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact le_top
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ']
    have ht : W (n * (k+1) + (k+1)) ≤ J 0 := by
      rw [show J 0 = W 1 * W 0 from rfl, Filtration.zero (W := W), Ideal.mul_top]
      exact Filtration.down (by omega)
    exact (le_inf le_rfl ht).trans ((hk _).trans
      (Ideal.mul_mono le_rfl ((Filtration.down (W := W) (by omega)).trans ih)))

variable {K Q : Type} [Field K] [CharP K 2] [CommRing Q] [Algebra K Q]
    [Algebra.FiniteType K Q] (D : Differential K Q) (m : Ideal Q)

/-- Boundaries with a primitive of order at least n. -/
def exactOrder (n : ℕ) : Ideal D.cycles where
  carrier := {x | ∃ y ∈ m ^ n, D.d y = x.val}
  zero_mem' := ⟨0, Ideal.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl'⟩ ⟨w, hw, hw'⟩
    exact ⟨y + w, (m ^ n).add_mem hy hw, by rw [map_add, rfl', hw']; rfl⟩
  smul_mem' := by
    rintro a _ ⟨y, hy, he⟩
    exact ⟨a.val * y, (m ^ n).mul_mem_left _ hy,
      by rw [D.product, D.d_cycle, mul_zero, add_zero, he]; rfl⟩

/-- A deeply vanishing boundary has a primitive vanishing to any
prescribed finite order, already in the global cochain ring. -/
theorem deep : ∃ c : ℕ, ∀ n x, D.d x ∈ m ^ (n+c) →
    ∃ y ∈ m ^ n, D.d y = D.d x := by
  let := cycle_rees_noetherian D m
  have h : Antitone (exactOrder D m) := by
    rintro n k h _ ⟨x, hx, he⟩
    exact ⟨x, Ideal.pow_le_pow_right h hx, he⟩
  have h' : ∀ i j, Z D m i * exactOrder D m j ≤ exactOrder D m (i+j) := by
    intro i j
    apply Ideal.mul_le.mpr
    rintro z hz _ ⟨x, hx, he⟩
    exact ⟨z.val * x, mul_pow_mem ((mem_Z D m).mp hz) hx,
      by rw [D.product, D.d_cycle, mul_zero, add_zero, he]; rfl⟩
  obtain ⟨c, hc⟩ := bounded_loss (Z D m) (exactOrder D m) h h'
  refine ⟨c, ?_⟩
  intro n x hx
  let z : D.cycles := ⟨D.d x, D.sq x⟩
  have he : z ∈ exactOrder D m ((n+c)-c) :=
    hc _ ⟨hx, ⟨x, by rw [pow_zero, Ideal.one_eq_top]; trivial, rfl⟩⟩
  rw [Nat.add_sub_cancel] at he
  exact he

end
end CharTwo.Local
