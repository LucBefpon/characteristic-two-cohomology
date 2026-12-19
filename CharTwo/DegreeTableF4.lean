import CharTwo.DegreeTableCheck
import Mathlib.Tactic.FinCases

/-!
# Type `F₄` Degree Table (`inputs/source/degrees.tex`, `eq:exceptional`)

Bourbaki numbering with nodes 0, 1 long and nodes 2, 3 short:
- 24 positive roots
- Cascade roots `2342, 0122, 0120, 0100`; cascade coroots `2321, 0111, 0110, 0100`
- Fundamental degrees `d(ω) = (2, 6, 4, 2)`, trivial opposition.
-/

namespace CharTwo.DegreeTable
section

set_option autoImplicit false

/-- Bourbaki Cartan matrix of `F₄` (first two nodes long, last two short). -/
def cartanF4L : List (List ℤ) :=
  [ [2, -1, 0, 0],
    [-1, 2, -2, 0],
    [0, -1, 2, -1],
    [0, 0, -1, 2] ]

/-- Symmetrizing diagonal of `F₄`: `(2, 2, 1, 1)`. -/
def symF4 : Fin 4 → ℤ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- Euclidean embedding of `F₄` simple roots into `ℤ^4` with `⟨α_i, α_j⟩ = 2 * C_{ij} * sym_j`. -/
private def embedF4 : Fin 4 → Fin 4 → ℤ
  | ⟨0, _⟩, k => ![0, 2, -2, 0] k
  | ⟨1, _⟩, k => ![0, 0, 2, -2] k
  | ⟨2, _⟩, k => ![0, 0, 0, 2] k
  | ⟨3, _⟩, k => ![1, -1, -1, -1] k

/-- Sorted `(root, coroot)` table for the 24 positive roots of `F₄`. -/
def rootsF4L : List (List ℤ × List ℤ) :=
  [ ([0, 0, 0, 1], [0, 0, 0, 1]),
    ([0, 0, 1, 0], [0, 0, 1, 0]),
    ([0, 0, 1, 1], [0, 0, 1, 1]),
    ([0, 1, 0, 0], [0, 1, 0, 0]),
    ([0, 1, 1, 0], [0, 2, 1, 0]),
    ([0, 1, 1, 1], [0, 2, 1, 1]),
    ([0, 1, 2, 0], [0, 1, 1, 0]),
    ([0, 1, 2, 1], [0, 2, 2, 1]),
    ([0, 1, 2, 2], [0, 1, 1, 1]),
    ([1, 0, 0, 0], [1, 0, 0, 0]),
    ([1, 1, 0, 0], [1, 1, 0, 0]),
    ([1, 1, 1, 0], [2, 2, 1, 0]),
    ([1, 1, 1, 1], [2, 2, 1, 1]),
    ([1, 1, 2, 0], [1, 1, 1, 0]),
    ([1, 1, 2, 1], [2, 2, 2, 1]),
    ([1, 1, 2, 2], [1, 1, 1, 1]),
    ([1, 2, 2, 0], [1, 2, 1, 0]),
    ([1, 2, 2, 1], [2, 4, 2, 1]),
    ([1, 2, 2, 2], [1, 2, 1, 1]),
    ([1, 2, 3, 1], [2, 4, 3, 1]),
    ([1, 2, 3, 2], [2, 4, 3, 2]),
    ([1, 2, 4, 2], [1, 2, 2, 1]),
    ([1, 3, 4, 2], [1, 3, 2, 1]),
    ([2, 3, 4, 2], [2, 3, 2, 1]) ]

/-- Balanced BST of `F₄` positive `(root, coroot)` pairs. -/
def treeF4 : RTree := RTree.ofSorted rootsF4L

/-- Kostant cascade roots of `F₄`: `2342, 0122, 0120, 0100`. -/
def cascadeF4L : List (List ℤ) :=
  [[2, 3, 4, 2], [0, 1, 2, 2], [0, 1, 2, 0], [0, 1, 0, 0]]

/-- Trivial opposition permutation of `F₄`. -/
def oppF4L : List ℕ := [0, 1, 2, 3]

private theorem checkRootsF4 : checkRootsL cartanF4L 4 treeF4 = true := by decide
private theorem checkCascadeF4 : checkCascadeL cartanF4L treeF4 treeF4.toRoots cascadeF4L = true := by decide
private theorem nodupCascadeF4 : cascadeF4L.Nodup := by decide
private theorem checkW0F4 : checkW0L cartanF4L 4 treeF4 cascadeF4L oppF4L = true := by decide

private theorem posDefF4 :
    ∀ x : Fin 4 → ℤ, x ≠ 0 →
      0 < gramForm (fun i j => ofList 4 (cartanF4L.getD i.val []) j) symF4 x x := by
  refine posDef_of_embed embedF4 2 (by omega) ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, embedF4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by omega
    funext i; fin_cases i
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2.1
    · exact hz.2.2.2

/-- The `F₄` Cartan root system. -/
def typeF4 : CartanSystem 4 :=
  mkCartanSystem 4 cartanF4L symF4
    (fun i => by fin_cases i <;> decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    posDefF4
    treeF4 cascadeF4L oppF4L
    checkRootsF4 checkCascadeF4 nodupCascadeF4 checkW0F4

theorem typeF4_N : typeF4.N = 24 := by
  rw [typeF4, mkCartanSystem_N]; rfl

theorem typeF4_cascade_roots :
    typeF4.cascade =
      {ofList 4 [2, 3, 4, 2], ofList 4 [0, 1, 2, 2],
       ofList 4 [0, 1, 2, 0], ofList 4 [0, 1, 0, 0]} := by
  ext x
  simp only [typeF4, mkCartanSystem, toFinsetOfList, List.mem_toFinset, List.mem_map,
    Finset.mem_insert, Finset.mem_singleton, cascadeF4L]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[2, 3, 4, 2], by simp, rfl⟩
    · exact ⟨[0, 1, 2, 2], by simp, rfl⟩
    · exact ⟨[0, 1, 2, 0], by simp, rfl⟩
    · exact ⟨[0, 1, 0, 0], by simp, rfl⟩

theorem typeF4_cascade_coroots :
    typeF4.cascade.image typeF4.coroot =
      {ofList 4 [2, 3, 2, 1], ofList 4 [0, 1, 1, 1],
       ofList 4 [0, 1, 1, 0], ofList 4 [0, 1, 0, 0]} := by
  ext x
  simp only [typeF4, mkCartanSystem, toFinsetOfList, Finset.mem_image, List.mem_toFinset,
    List.mem_map, Finset.mem_insert, Finset.mem_singleton, cascadeF4L]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · left; funext i; fin_cases i <;> decide
    · right; left; funext i; fin_cases i <;> decide
    · right; right; left; funext i; fin_cases i <;> decide
    · right; right; right; funext i; fin_cases i <;> decide
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨ofList 4 [2, 3, 4, 2], ⟨[2, 3, 4, 2], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 4 [0, 1, 2, 2], ⟨[0, 1, 2, 2], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 4 [0, 1, 2, 0], ⟨[0, 1, 2, 0], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide
    · refine ⟨ofList 4 [0, 1, 0, 0], ⟨[0, 1, 0, 0], by simp, rfl⟩, ?_⟩
      funext i; fin_cases i <;> decide

/-- Fundamental degrees of `F₄`: `d(ω) = (2, 6, 4, 2)`. -/
theorem typeF4_fundDegree (i : Fin 4) :
    typeF4.fundDegree i = ![2, 6, 4, 2] i := by
  rw [CartanSystem.fundDegree, typeF4, mkCartanSystem_η]
  fin_cases i <;> decide

/-- Fundamental heights of `F₄`: `h(ω) = (22, 42, 30, 16)`. -/
theorem typeF4_fundHeight (i : Fin 4) :
    typeF4.fundHeight i = ![22, 42, 30, 16] i := by
  rw [CartanSystem.fundHeight, typeF4, mkCartanSystem_twiceRho]
  fin_cases i <;> decide

/-- Opposition on `F₄` is trivial. -/
theorem typeF4_opp (i : Fin 4) : typeF4.opp i = i := by
  fin_cases i <;> rfl

end
end CharTwo.DegreeTable
