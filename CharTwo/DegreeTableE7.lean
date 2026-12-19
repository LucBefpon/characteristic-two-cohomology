import CharTwo.DegreeTableCheck
import Mathlib.Tactic.FinCases

/-!
# Type `E₇` Degree Table (`inputs/source/degrees.tex`, `eq:exceptional`)

Bourbaki numbering (node 1 attached to node 3 in 0-indexed `Fin 7`):
- 63 positive roots (simply laced: coroots = roots)
- Cascade coroots `2234321, 0112221, 0112100, 0100000, 0010000, 0000100, 0000001`
- Fundamental degrees `d(ω) = (2, 5, 6, 8, 7, 4, 3)`
- Fundamental heights `h(ω) = (34, 49, 66, 96, 75, 52, 27)`
- Trivial opposition.
-/

namespace CharTwo.DegreeTable
section

set_option autoImplicit false

/-- Bourbaki Cartan matrix of `E₇` (0-indexed: node 1 attached to node 3). -/
def cartanE7L : List (List ℤ) :=
  [ [ 2,  0, -1,  0,  0,  0,  0],
    [ 0,  2,  0, -1,  0,  0,  0],
    [-1,  0,  2, -1,  0,  0,  0],
    [ 0, -1, -1,  2, -1,  0,  0],
    [ 0,  0,  0, -1,  2, -1,  0],
    [ 0,  0,  0,  0, -1,  2, -1],
    [ 0,  0,  0,  0,  0, -1,  2] ]

/-- Euclidean embedding of `E₇` simple roots into `ℤ^8` with `⟨α_i, α_j⟩ = 4 * C_{ij}`. -/
private def embedE7 : Fin 7 → Fin 8 → ℤ
  | ⟨0, _⟩, k => ![1, -1, -1, -1, -1, -1, -1, 1] k
  | ⟨1, _⟩, k => ![2, 2, 0, 0, 0, 0, 0, 0] k
  | ⟨2, _⟩, k => ![-2, 2, 0, 0, 0, 0, 0, 0] k
  | ⟨3, _⟩, k => ![0, -2, 2, 0, 0, 0, 0, 0] k
  | ⟨4, _⟩, k => ![0, 0, -2, 2, 0, 0, 0, 0] k
  | ⟨5, _⟩, k => ![0, 0, 0, -2, 2, 0, 0, 0] k
  | ⟨6, _⟩, k => ![0, 0, 0, 0, -2, 2, 0, 0] k

/-- Sorted list of the 63 positive roots of `E₇` (simply laced: coroot = root). -/
def rootsE7L : List (List ℤ) :=
  [ [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 0],
    [0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0],
    [0, 0, 1, 1, 1, 0, 0], [0, 0, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 1],
    [0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0],
    [0, 1, 0, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1], [0, 1, 1, 1, 0, 0, 0],
    [0, 1, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 1],
    [0, 1, 1, 2, 1, 0, 0], [0, 1, 1, 2, 1, 1, 0], [0, 1, 1, 2, 1, 1, 1],
    [0, 1, 1, 2, 2, 1, 0], [0, 1, 1, 2, 2, 1, 1], [0, 1, 1, 2, 2, 2, 1],
    [1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0],
    [1, 0, 1, 1, 1, 0, 0], [1, 0, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 0],
    [1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 0, 0], [1, 1, 1, 2, 1, 1, 0],
    [1, 1, 1, 2, 1, 1, 1], [1, 1, 1, 2, 2, 1, 0], [1, 1, 1, 2, 2, 1, 1],
    [1, 1, 1, 2, 2, 2, 1], [1, 1, 2, 2, 1, 0, 0], [1, 1, 2, 2, 1, 1, 0],
    [1, 1, 2, 2, 1, 1, 1], [1, 1, 2, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1, 1],
    [1, 1, 2, 2, 2, 2, 1], [1, 1, 2, 3, 2, 1, 0], [1, 1, 2, 3, 2, 1, 1],
    [1, 1, 2, 3, 2, 2, 1], [1, 1, 2, 3, 3, 2, 1], [1, 2, 2, 3, 2, 1, 0],
    [1, 2, 2, 3, 2, 1, 1], [1, 2, 2, 3, 2, 2, 1], [1, 2, 2, 3, 3, 2, 1],
    [1, 2, 2, 4, 3, 2, 1], [1, 2, 3, 4, 3, 2, 1], [2, 2, 3, 4, 3, 2, 1] ]

/-- Balanced BST of `E₇` positive `(root, coroot)` pairs. -/
def treeE7 : RTree := RTree.ofSorted (rootsE7L.map fun r => (r, r))

/-- Kostant cascade roots (= coroots) of `E₇`:
`2234321, 0112221, 0112100, 0100000, 0010000, 0000100, 0000001`. -/
def cascadeE7L : List (List ℤ) :=
  [ [2, 2, 3, 4, 3, 2, 1],
    [0, 1, 1, 2, 2, 2, 1],
    [0, 1, 1, 2, 1, 0, 0],
    [0, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1] ]

/-- Trivial opposition permutation of `E₇`. -/
def oppE7L : List ℕ := [0, 1, 2, 3, 4, 5, 6]

private theorem checkRootsE7 : checkRootsL cartanE7L 7 treeE7 = true := by decide
private theorem checkCascadeE7 : checkCascadeL cartanE7L treeE7 treeE7.toRoots cascadeE7L = true := by decide
private theorem nodupCascadeE7 : cascadeE7L.Nodup := by decide
private theorem checkW0E7 : checkW0L cartanE7L 7 treeE7 cascadeE7L oppE7L = true := by decide

private theorem posDefE7 :
    ∀ x : Fin 7 → ℤ, x ≠ 0 →
      0 < gramForm (fun i j => ofList 7 (cartanE7L.getD i.val []) j) (fun _ => 1) x x := by
  refine posDef_of_embed embedE7 4 (by omega) ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    have h4 := hx 4; have h5 := hx 5; have h7 := hx 7
    simp only [Fin.sum_univ_seven, embedE7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h7
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by omega
    funext i; fin_cases i
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2.1
    · exact hz.2.2.2.1
    · exact hz.2.2.2.2.1
    · exact hz.2.2.2.2.2.1
    · exact hz.2.2.2.2.2.2

/-- The `E₇` Cartan root system. -/
def typeE7 : CartanSystem 7 :=
  mkCartanSystem 7 cartanE7L (fun _ => 1)
    (fun _ => by omega)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    posDefE7
    treeE7 cascadeE7L oppE7L
    checkRootsE7 checkCascadeE7 nodupCascadeE7 checkW0E7

theorem typeE7_N : typeE7.N = 63 := by
  rw [typeE7, mkCartanSystem_N]; rfl

theorem typeE7_cascade_coroots :
    typeE7.cascade.image typeE7.coroot =
      {ofList 7 [2, 2, 3, 4, 3, 2, 1], ofList 7 [0, 1, 1, 2, 2, 2, 1],
       ofList 7 [0, 1, 1, 2, 1, 0, 0], ofList 7 [0, 1, 0, 0, 0, 0, 0],
       ofList 7 [0, 0, 1, 0, 0, 0, 0], ofList 7 [0, 0, 0, 0, 1, 0, 0],
       ofList 7 [0, 0, 0, 0, 0, 0, 1]} := by
  ext x
  simp only [typeE7, mkCartanSystem, toFinsetOfList, Finset.mem_image, List.mem_toFinset,
    List.mem_map, Finset.mem_insert, Finset.mem_singleton, cascadeE7L]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; funext i; fin_cases i <;> decide
    · right; left; funext i; fin_cases i <;> decide
    · right; right; left; funext i; fin_cases i <;> decide
    · right; right; right; left; funext i; fin_cases i <;> decide
    · right; right; right; right; left; funext i; fin_cases i <;> decide
    · right; right; right; right; right; left; funext i; fin_cases i <;> decide
    · right; right; right; right; right; right; funext i; fin_cases i <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨ofList 7 [2, 2, 3, 4, 3, 2, 1], ⟨[2, 2, 3, 4, 3, 2, 1], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 7 [0, 1, 1, 2, 2, 2, 1], ⟨[0, 1, 1, 2, 2, 2, 1], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 7 [0, 1, 1, 2, 1, 0, 0], ⟨[0, 1, 1, 2, 1, 0, 0], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 7 [0, 1, 0, 0, 0, 0, 0], ⟨[0, 1, 0, 0, 0, 0, 0], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 7 [0, 0, 1, 0, 0, 0, 0], ⟨[0, 0, 1, 0, 0, 0, 0], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 7 [0, 0, 0, 0, 1, 0, 0], ⟨[0, 0, 0, 0, 1, 0, 0], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 7 [0, 0, 0, 0, 0, 0, 1], ⟨[0, 0, 0, 0, 0, 0, 1], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide

/-- Fundamental degrees of `E₇`: `d(ω) = (2, 5, 6, 8, 7, 4, 3)`. -/
theorem typeE7_fundDegree (i : Fin 7) :
    typeE7.fundDegree i = ![2, 5, 6, 8, 7, 4, 3] i := by
  rw [CartanSystem.fundDegree, typeE7, mkCartanSystem_η]
  fin_cases i <;> decide

/-- Fundamental heights of `E₇`: `h(ω) = (34, 49, 66, 96, 75, 52, 27)`. -/
theorem typeE7_fundHeight (i : Fin 7) :
    typeE7.fundHeight i = ![34, 49, 66, 96, 75, 52, 27] i := by
  rw [CartanSystem.fundHeight, typeE7, mkCartanSystem_twiceRho]
  fin_cases i <;> decide

/-- Opposition on `E₇` is trivial. -/
theorem typeE7_opp (i : Fin 7) : typeE7.opp i = i := by
  fin_cases i <;> rfl

end
end CharTwo.DegreeTable
