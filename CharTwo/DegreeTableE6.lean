import CharTwo.DegreeTableCheck
import Mathlib.Tactic.FinCases

/-!
# Type `E₆` Degree Table (`inputs/source/degrees.tex`, `eq:exceptional`)

Bourbaki numbering (node 1 attached to node 3 in 0-indexed `Fin 6`):
- 36 positive roots (simply laced: coroots = roots)
- Cascade coroots `122321, 101111, 001110, 000100`
- Successive perpendicular subsystems `A₅` (15 roots), `A₃` (6 roots), `A₁` (1 root)
- Fundamental degrees `d(ω) = (2, 2, 4, 6, 4, 2)`
- Opposition swaps `(0, 5)` and `(2, 4)` and fixes `1, 3` (`orbitCount = 4`).
-/

namespace CharTwo.DegreeTable
section

set_option autoImplicit false

/-- Bourbaki Cartan matrix of `E₆` (0-indexed: node 1 attached to node 3). -/
def cartanE6L : List (List ℤ) :=
  [ [ 2,  0, -1,  0,  0,  0],
    [ 0,  2,  0, -1,  0,  0],
    [-1,  0,  2, -1,  0,  0],
    [ 0, -1, -1,  2, -1,  0],
    [ 0,  0,  0, -1,  2, -1],
    [ 0,  0,  0,  0, -1,  2] ]

/-- Euclidean embedding of `E₆` simple roots into `ℤ^8` with `⟨α_i, α_j⟩ = 4 * C_{ij}`. -/
private def embedE6 : Fin 6 → Fin 8 → ℤ
  | ⟨0, _⟩, k => ![1, -1, -1, -1, -1, -1, -1, 1] k
  | ⟨1, _⟩, k => ![2, 2, 0, 0, 0, 0, 0, 0] k
  | ⟨2, _⟩, k => ![-2, 2, 0, 0, 0, 0, 0, 0] k
  | ⟨3, _⟩, k => ![0, -2, 2, 0, 0, 0, 0, 0] k
  | ⟨4, _⟩, k => ![0, 0, -2, 2, 0, 0, 0, 0] k
  | ⟨5, _⟩, k => ![0, 0, 0, -2, 2, 0, 0, 0] k

/-- Sorted list of the 36 positive roots of `E₆` (simply laced: coroot = root). -/
def rootsE6L : List (List ℤ) :=
  [ [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1],
    [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1],
    [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 1, 0],
    [0, 0, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0],
    [0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1], [0, 1, 1, 1, 0, 0],
    [0, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 0],
    [0, 1, 1, 2, 1, 1], [0, 1, 1, 2, 2, 1], [1, 0, 0, 0, 0, 0],
    [1, 0, 1, 0, 0, 0], [1, 0, 1, 1, 0, 0], [1, 0, 1, 1, 1, 0],
    [1, 0, 1, 1, 1, 1], [1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0],
    [1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1],
    [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 1, 0], [1, 1, 2, 2, 1, 1],
    [1, 1, 2, 2, 2, 1], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1] ]

/-- Balanced BST of `E₆` positive `(root, coroot)` pairs. -/
def treeE6 : RTree := RTree.ofSorted (rootsE6L.map fun r => (r, r))

/-- Kostant cascade roots (= coroots) of `E₆`: `122321, 101111, 001110, 000100`. -/
def cascadeE6L : List (List ℤ) :=
  [ [1, 2, 2, 3, 2, 1],
    [1, 0, 1, 1, 1, 1],
    [0, 0, 1, 1, 1, 0],
    [0, 0, 0, 1, 0, 0] ]

/-- Opposition permutation of `E₆`: swaps `(0, 5)` and `(2, 4)`, fixes `1, 3`. -/
def oppE6L : List ℕ := [5, 1, 4, 3, 2, 0]

private theorem checkRootsE6 : checkRootsL cartanE6L 6 treeE6 = true := by decide
private theorem checkCascadeE6 : checkCascadeL cartanE6L treeE6 treeE6.toRoots cascadeE6L = true := by decide
private theorem nodupCascadeE6 : cascadeE6L.Nodup := by decide
private theorem checkW0E6 : checkW0L cartanE6L 6 treeE6 cascadeE6L oppE6L = true := by decide

private theorem posDefE6 :
    ∀ x : Fin 6 → ℤ, x ≠ 0 →
      0 < gramForm (fun i j => ofList 6 (cartanE6L.getD i.val []) j) (fun _ => 1) x x := by
  refine posDef_of_embed embedE6 4 (by omega) ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    have h4 := hx 4; have h7 := hx 7
    simp only [Fin.sum_univ_six, embedE6, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3 h4 h7
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 := by omega
    funext i; fin_cases i
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2.1
    · exact hz.2.2.2.1
    · exact hz.2.2.2.2.1
    · exact hz.2.2.2.2.2

/-- The `E₆` Cartan root system. -/
def typeE6 : CartanSystem 6 :=
  mkCartanSystem 6 cartanE6L (fun _ => 1)
    (fun _ => by omega)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    posDefE6
    treeE6 cascadeE6L oppE6L
    checkRootsE6 checkCascadeE6 nodupCascadeE6 checkW0E6

theorem typeE6_N : typeE6.N = 36 := by
  rw [typeE6, mkCartanSystem_N]; rfl

theorem typeE6_cascade_coroots :
    typeE6.cascade.image typeE6.coroot =
      {ofList 6 [1, 2, 2, 3, 2, 1], ofList 6 [1, 0, 1, 1, 1, 1],
       ofList 6 [0, 0, 1, 1, 1, 0], ofList 6 [0, 0, 0, 1, 0, 0]} := by
  ext x
  simp only [typeE6, mkCartanSystem, toFinsetOfList, Finset.mem_image, List.mem_toFinset,
    List.mem_map, Finset.mem_insert, Finset.mem_singleton, cascadeE6L]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · left; funext i; fin_cases i <;> decide
    · right; left; funext i; fin_cases i <;> decide
    · right; right; left; funext i; fin_cases i <;> decide
    · right; right; right; funext i; fin_cases i <;> decide
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨ofList 6 [1, 2, 2, 3, 2, 1], ⟨[1, 2, 2, 3, 2, 1], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 6 [1, 0, 1, 1, 1, 1], ⟨[1, 0, 1, 1, 1, 1], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 6 [0, 0, 1, 1, 1, 0], ⟨[0, 0, 1, 1, 1, 0], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 6 [0, 0, 0, 1, 0, 0], ⟨[0, 0, 0, 1, 0, 0], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide

/-- Successive perpendicular subsystems of the `E₆` cascade are `A₅` (15 positive roots on
nodes `{0, 2, 3, 4, 5}`), `A₃` (6 positive roots on `{2, 3, 4}`), and `A₁` (1 positive root
`{000100}` on `{3}`). -/
theorem typeE6_perp_subsystems :
    let S₁ := rootsE6L.filter (fun b => pairL cartanE6L b [1, 2, 2, 3, 2, 1] == 0)
    let S₂ := S₁.filter (fun b => pairL cartanE6L b [1, 0, 1, 1, 1, 1] == 0)
    let S₃ := S₂.filter (fun b => pairL cartanE6L b [0, 0, 1, 1, 1, 0] == 0)
    S₁.length = 15 ∧ S₂.length = 6 ∧ S₃.length = 1 ∧
    S₁.all (fun b => b.getD 1 0 == 0) = true ∧
    S₂.all (fun b => b.getD 0 0 == 0 && b.getD 1 0 == 0 && b.getD 5 0 == 0) = true ∧
    S₃ = [[0, 0, 0, 1, 0, 0]] := by
  decide

/-- Fundamental degrees of `E₆`: `d(ω) = (2, 2, 4, 6, 4, 2)`. -/
theorem typeE6_fundDegree (i : Fin 6) :
    typeE6.fundDegree i = ![2, 2, 4, 6, 4, 2] i := by
  rw [CartanSystem.fundDegree, typeE6, mkCartanSystem_η]
  fin_cases i <;> decide

/-- Fundamental heights of `E₆`: `h(ω) = (16, 22, 30, 42, 30, 16)`. -/
theorem typeE6_fundHeight (i : Fin 6) :
    typeE6.fundHeight i = ![16, 22, 30, 42, 30, 16] i := by
  rw [CartanSystem.fundHeight, typeE6, mkCartanSystem_twiceRho]
  fin_cases i <;> decide

/-- Opposition on `E₆` swaps `(0, 5)` and `(2, 4)` and fixes `1` and `3`. -/
theorem typeE6_opp :
    typeE6.opp 0 = 5 ∧ typeE6.opp 1 = 1 ∧ typeE6.opp 2 = 4 ∧
    typeE6.opp 3 = 3 ∧ typeE6.opp 4 = 2 ∧ typeE6.opp 5 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `E₆` has 4 opposition orbits on its 6 fundamental weights. -/
theorem typeE6_orbitCount : typeE6.orbitCount = 4 := by
  unfold CartanSystem.orbitCount
  decide

end
end CharTwo.DegreeTable
