import CharTwo.Chain

/-! # Flatten countably many finite lists while retaining every stage of every list -/

namespace PhaseTwo.GroundSequence
noncomputable section
set_option autoImplicit false


/-- Enumerate each complete finite interval, retaining the repeated endpoints. -/
theorem schedule (len : ℕ → ℕ) :
    ∃ a b : ℕ → ℕ, (a 0 = 0 ∧ b 0 = 0) ∧
      (∀ i, b i ≤ len (a i)) ∧
      (∀ i, (a (i+1) = a i ∧ b (i+1) = b i + 1) ∨
        (b i = len (a i) ∧ a (i+1) = a i + 1 ∧ b (i+1) = 0)) ∧
      (∀ n k, k ≤ len n → ∃ i, a i = n ∧ b i = k) := by
  let next (p : ℕ × ℕ) := if p.2 < len p.1 then (p.1,p.2+1) else (p.1+1,0)
  let state (i : ℕ) : ℕ × ℕ := Nat.rec (0,0) (fun _ p => next p) i
  have succ (i : ℕ) : state (i+1) = next (state i) := rfl
  have bound (i : ℕ) : (state i).2 ≤ len (state i).1 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i _ =>
      rw [succ]
      unfold next
      split
      · next h => exact h
      exact Nat.zero_le _
  have advance (i n : ℕ) (hi : state i = (n,0)) (k : ℕ) (hk : k ≤ len n) :
      state (i+k) = (n,k) := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [← Nat.add_assoc,succ,ih (by omega)]
      exact ite_eq_left hk
  have reaches (n : ℕ) : ∃ j, state j = (n,0) := by
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨j+len n+1,?_⟩
      rw [succ,advance j n hj _ le_rfl]
      exact ite_eq_right (lt_irrefl _)
  refine ⟨fun i => (state i).1,fun i => (state i).2,⟨rfl,rfl⟩,bound,?_,?_⟩
  · intro i
    dsimp only
    rw [succ]
    unfold next
    split
    · exact Or.inl ⟨rfl,rfl⟩
    next h => exact Or.inr ⟨le_antisymm (bound _) (le_of_not_gt h),rfl,rfl⟩
  intro n k hk
  obtain ⟨i,hi⟩ := reaches n
  exact ⟨i+k,congrArg Prod.fst (advance i n hi k hk),congrArg Prod.snd (advance i n hi k hk)⟩
end
end PhaseTwo.GroundSequence
