import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic

/-! # Joining a countable family of finite chains, allowing empty chains -/
namespace CharTwo
set_option autoImplicit false
variable {M : Type} (R : M → M → Prop)

/-- A finite chain of R-steps with a specified initial and terminal value. -/
def Chain (a b : M) : Prop :=
  ∃ (n : ℕ) (f : ℕ → M), f 0 = a ∧ f n = b ∧ ∀ i < n, R (f i) (f (i+1))

namespace Chain
variable {R} {a b c : M}

theorem refl (a : M) : Chain R a a :=
  ⟨0,fun _ => a,rfl,rfl,by intro i h; omega⟩

theorem snoc (h : Chain R a b) (step : R b c) : Chain R a c := by
  obtain ⟨n,f,h₀,hn,h⟩ := h
  refine ⟨n+1,fun i => if i ≤ n then f i else c, (ite_eq_left (Nat.zero_le n)).trans h₀,
    ite_eq_right (by omega), fun i hi => ?_⟩
  dsimp only
  rw [ite_eq_left (by omega : i ≤ n)]
  split
  · exact h i (by omega)
  · have he : i = n := by omega
    rw [he,hn]
    exact step

/-- Splice the chains with one extra repeated endpoint for each block.
Thus an infinite tail of empty blocks also gives a sequence. -/
theorem join (x : ℕ → M) (h : ∀ n, Chain R (x n) (x (n+1))) (stay : ∀ n, R (x n) (x n)) :
    ∃ f : ℕ → M, f 0 = x 0 ∧ (∀ i, R (f i) (f (i+1))) ∧ ∀ n, ∃ j, f j = x n := by
  choose l s h₀ he hs using h
  let next (p : ℕ × ℕ) := if p.2 < l p.1 then (p.1,p.2+1) else (p.1+1,0)
  let state (i : ℕ) : ℕ × ℕ := Nat.rec (0,0) (fun _ p => next p) i
  have succ (i : ℕ) : state (i+1) = next (state i) := rfl
  have bound (i : ℕ) : (state i).2 ≤ l (state i).1 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [succ]
      unfold next
      split
      · next h => exact h
      · exact Nat.zero_le _
  have advance (i n : ℕ) (hi : state i = (n,0)) (k : ℕ) (hk : k ≤ l n) :
      state (i+k) = (n,k) := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [← Nat.add_assoc, succ, ih (by omega)]
      exact ite_eq_left hk
  have reaches (n : ℕ) : ∃ j, state j = (n,0) := by
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨j+l n+1,?_⟩
      rw [succ, advance j n hj (l n) le_rfl]
      exact ite_eq_right (lt_irrefl _)
  refine ⟨fun i => s (state i).1 (state i).2, h₀ 0, fun i => ?_, fun n => ?_⟩
  · dsimp only
    rw [succ]
    unfold next
    split
    · next h => exact hs _ _ h
    · next hn =>
      have eq := le_antisymm (bound i) (le_of_not_gt hn)
      rw [eq, he, h₀]
      exact stay _
  · obtain ⟨j,hj⟩ := reaches n
    refine ⟨j,?_⟩
    dsimp only
    rw [hj]
    exact h₀ n

end Chain
end CharTwo
