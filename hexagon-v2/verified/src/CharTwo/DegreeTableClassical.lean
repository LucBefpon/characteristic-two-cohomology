import CharTwo.DegreeTableA
import CharTwo.DegreeTableB
import CharTwo.DegreeTableC
import CharTwo.DegreeTableD

/-!
# Classical Degree Tables (`inputs/source/degrees.tex` & `introduction.tex`)

Umbrella summary of the classical root systems `A_{m-1}`, `C_n`, `B_n`, `D_n`,
the `SL₄` (`A₃`) height-12 illustration, and the `B_{4j+1}` first odd cohomology theorem.
-/

namespace CharTwo.DegreeTable
section

set_option autoImplicit false

/-- Umbrella summary of all classical degree tables (`A_{m-1}`, `C_n`, `B_n`, `D_n`),
fundamental degrees, opposition involutions, `SL₄` height-12 solutions, and `B_{4j+1}`
first odd cohomology thresholds. -/
theorem classicalDegreeTables :
    -- Type A_{m-1} (m ≥ 2, indexed by n = m - 1 ≥ 1)
    (∀ (m : ℕ), 2 ≤ m → ∀ (i : Fin (m - 1)),
      (typeA (m - 1)).fundDegree i = (min (i.val + 1) (m - 1 - i.val) : ℤ) ∧
      ((typeA (m - 1)).opp i).val = m - 2 - i.val) ∧
    -- SL_4 (A_3) height-12 illustration
    (∀ c : Fin 3 → ℕ, (typeA 3).DomSelfDual c →
      ((typeA 3).weightHeight (fun i => (c i : ℤ)) = 12 ↔
        (c 0 = 2 ∧ c 1 = 0 ∧ c 2 = 2 ∧ (typeA 3).weightDegree (fun i => (c i : ℤ)) = 4) ∨
        (c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ (typeA 3).weightDegree (fun i => (c i : ℤ)) = 6))) ∧
    -- Type C_n (n ≥ 1)
    (∀ (n : ℕ) (i : Fin n),
      (typeC n).fundDegree i = (i.val + 1 : ℤ) ∧ (typeC n).opp i = i) ∧
    -- Type B_n (n ≥ 2)
    (∀ (n : ℕ) (i : Fin n),
      (typeB n).fundDegree i =
        (if i.val + 1 < n then (2 * (i.val / 2 + 1) : ℤ) else ((n + 1) / 2 : ℤ)) ∧
      (typeB n).opp i = i) ∧
    -- Type B_{4j+1} (j ≥ 1) threshold
    (∀ (j : ℕ), 1 ≤ j →
      (∀ (c : Fin (4 * j + 1) → ℕ) (q : ℕ), Odd q → q < 2 * j + 1 →
        (∑ i : Fin (4 * j + 1), (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i) ≠ q) ∧
      (∀ c : Fin (4 * j + 1) → ℕ,
        (∑ i : Fin (4 * j + 1), (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i) = (2 * j + 1 : ℤ) ↔
          c = fun i => if i = ⟨4 * j, by omega⟩ then 1 else 0)) ∧
    -- Type D_n (n ≥ 3)
    (∀ (n : ℕ) (hn : 3 ≤ n),
      (∀ i : Fin n,
        (typeD n hn).fundDegree i =
          if i.val + 2 < n then (2 * (i.val / 2 + 1) : ℤ) else (n / 2 : ℤ)) ∧
      (∀ i : Fin n, i.val + 2 < n → (typeD n hn).opp i = i) ∧
      (Even n → ∀ i : Fin n, (typeD n hn).opp i = i) ∧
      (Odd n →
        (typeD n hn).opp ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ ∧
        (typeD n hn).opp ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm i
    refine ⟨?_, ?_⟩
    · rw [typeA_fundDegree]
      have hi := i.isLt
      congr 1; omega
    · rw [typeA_opp]; omega
  · intro c hsd
    exact sl4_height_twelve_solutions c hsd
  · intro n i
    exact ⟨typeC_fundDegree n i, typeC_opp n i⟩
  · intro n i
    exact ⟨typeB_fundDegree n i, typeB_opp n i⟩
  · intro j hj
    exact typeB_4j1_odd_threshold j hj
  · intro n hn
    obtain ⟨h1, h2, h3⟩ := typeD_opp n hn
    exact ⟨typeD_fundDegree n hn, h1, h2, h3⟩

end
end CharTwo.DegreeTable
