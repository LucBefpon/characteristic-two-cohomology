import CharTwo.DegreeTableCheck
import Mathlib.Tactic.FinCases

/-!
# Type `G₂` Degree Table (`inputs/source/degrees.tex`, `eq:exceptional`)

Bourbaki numbering with node 0 short and node 1 long (`C = [[2, -1], [-3, 2]]`):
- 6 positive roots
- Cascade roots `32, 10`; cascade coroots `12, 10`
- Fundamental degrees `d(ω) = (2, 2)`, trivial opposition.
-/

namespace CharTwo.DegreeTable
section

set_option autoImplicit false

/-- Bourbaki Cartan matrix of `G₂` (node 0 short, node 1 long). -/
def cartanG2L : List (List ℤ) :=
  [[2, -1], [-3, 2]]

/-- Symmetrizing diagonal of `G₂`: `sym 0 = 1`, `sym 1 = 3`. -/
def symG2 : Fin 2 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3

/-- Euclidean embedding of `G₂` simple roots into `ℤ^3` with `⟨α_i, α_j⟩ = C_{ij} sym_j`. -/
private def embedG2 : Fin 2 → Fin 3 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => -2
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1

/-- Sorted `(root, coroot)` table for the 6 positive roots of `G₂`. -/
def rootsG2L : List (List ℤ × List ℤ) :=
  [ ([0, 1], [0, 1]),
    ([1, 0], [1, 0]),
    ([1, 1], [1, 3]),
    ([2, 1], [2, 3]),
    ([3, 1], [1, 1]),
    ([3, 2], [1, 2]) ]

/-- Balanced BST of `G₂` positive `(root, coroot)` pairs. -/
def treeG2 : RTree := RTree.ofSorted rootsG2L

/-- Kostant cascade roots of `G₂`: `32, 10` (coroots `12, 10`). -/
def cascadeG2L : List (List ℤ) :=
  [[3, 2], [1, 0]]

/-- Trivial opposition permutation of `G₂`. -/
def oppG2L : List ℕ := [0, 1]

private theorem checkRootsG2 : checkRootsL cartanG2L 2 treeG2 = true := by decide
private theorem checkCascadeG2 : checkCascadeL cartanG2L treeG2 treeG2.toRoots cascadeG2L = true := by decide
private theorem nodupCascadeG2 : cascadeG2L.Nodup := by decide
private theorem checkW0G2 : checkW0L cartanG2L 2 treeG2 cascadeG2L oppG2L = true := by decide

private theorem posDefG2 :
    ∀ x : Fin 2 → ℤ, x ≠ 0 →
      0 < gramForm (fun i j => ofList 2 (cartanG2L.getD i.val []) j) symG2 x x := by
  refine posDef_of_embed embedG2 1 (by omega) ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [Fin.sum_univ_two, embedG2] at h0 h1 h2
    have hz : x 0 = 0 ∧ x 1 = 0 := by omega
    funext i; fin_cases i
    · exact hz.1
    · exact hz.2

/-- The `G₂` Cartan root system. -/
def typeG2 : CartanSystem 2 :=
  mkCartanSystem 2 cartanG2L symG2
    (fun i => by fin_cases i <;> decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    posDefG2
    treeG2 cascadeG2L oppG2L
    checkRootsG2 checkCascadeG2 nodupCascadeG2 checkW0G2

theorem typeG2_N : typeG2.N = 6 := by
  rw [typeG2, mkCartanSystem_N]; rfl

theorem typeG2_cascade_coroots :
    typeG2.cascade.image typeG2.coroot = {ofList 2 [1, 2], ofList 2 [1, 0]} := by
  ext x
  simp only [typeG2, mkCartanSystem, toFinsetOfList, Finset.mem_image, List.mem_toFinset,
    List.mem_map, Finset.mem_insert, Finset.mem_singleton, cascadeG2L]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · left; funext i; fin_cases i <;> decide
    · rcases List.mem_cons.mp hb with rfl | hb
      · right; funext i; fin_cases i <;> decide
      · cases hb
  · rintro (rfl | rfl)
    · refine ⟨ofList 2 [3, 2], ⟨[3, 2], List.mem_cons_self, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 2 [1, 0], ⟨[1, 0], List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide

/-- Fundamental degrees of `G₂`: `d(ω) = (2, 2)`. -/
theorem typeG2_fundDegree (i : Fin 2) :
    typeG2.fundDegree i = ![2, 2] i := by
  rw [CartanSystem.fundDegree, typeG2, mkCartanSystem_η]
  fin_cases i <;> decide

/-- Fundamental heights of `G₂`: `h(ω) = (6, 10)`. -/
theorem typeG2_fundHeight (i : Fin 2) :
    typeG2.fundHeight i = ![6, 10] i := by
  rw [CartanSystem.fundHeight, typeG2, mkCartanSystem_twiceRho]
  fin_cases i <;> decide

/-- Opposition on `G₂` is trivial. -/
theorem typeG2_opp (i : Fin 2) : typeG2.opp i = i := by
  fin_cases i <;> rfl

end
end CharTwo.DegreeTable
