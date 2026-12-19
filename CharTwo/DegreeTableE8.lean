import CharTwo.DegreeTableE7
import Mathlib.Tactic.FinCases

/-!
# Type `E₈` Degree Table (`inputs/source/degrees.tex`, `eq:exceptional`)

Bourbaki numbering (node 1 attached to node 3 in 0-indexed `Fin 8`):
- 120 positive roots (simply laced: coroots = roots)
- First cascade coroot `23465432`; its perpendicular subsystem is the exact `E₇` root system
  on the first 7 nodes (63 positive roots, with final `0` appended)
- Fundamental degrees `d(ω) = (4, 8, 10, 14, 12, 8, 6, 2)`
- Fundamental heights `h(ω) = (92, 136, 182, 270, 220, 168, 114, 58)`
- Trivial opposition.
-/

namespace CharTwo.DegreeTable
section

set_option autoImplicit false

/-- Bourbaki Cartan matrix of `E₈` (0-indexed: node 1 attached to node 3). -/
def cartanE8L : List (List ℤ) :=
  [ [ 2,  0, -1,  0,  0,  0,  0,  0],
    [ 0,  2,  0, -1,  0,  0,  0,  0],
    [-1,  0,  2, -1,  0,  0,  0,  0],
    [ 0, -1, -1,  2, -1,  0,  0,  0],
    [ 0,  0,  0, -1,  2, -1,  0,  0],
    [ 0,  0,  0,  0, -1,  2, -1,  0],
    [ 0,  0,  0,  0,  0, -1,  2, -1],
    [ 0,  0,  0,  0,  0,  0, -1,  2] ]

/-- Rows of the Euclidean embedding of `E₈` simple roots into `ℤ^8` with `⟨α_i, α_j⟩ = 4 * C_{ij}`. -/
private def embedE8L : List (List ℤ) :=
  [ [ 1, -1, -1, -1, -1, -1, -1,  1],
    [ 2,  2,  0,  0,  0,  0,  0,  0],
    [-2,  2,  0,  0,  0,  0,  0,  0],
    [ 0, -2,  2,  0,  0,  0,  0,  0],
    [ 0,  0, -2,  2,  0,  0,  0,  0],
    [ 0,  0,  0, -2,  2,  0,  0,  0],
    [ 0,  0,  0,  0, -2,  2,  0,  0],
    [ 0,  0,  0,  0,  0, -2,  2,  0] ]

private def embedE8 (i k : Fin 8) : ℤ :=
  ofList 8 (embedE8L.getD i.val []) k

private abbrev nd (r : List ℤ) (l ri : RTree) : RTree := .node r r l ri
private abbrev lf (r : List ℤ) : RTree := .node r r .empty .empty

/-- Literal depth-7 balanced BST of the 120 positive `(root, coroot)` pairs of `E₈`
(simply laced: coroot = root). -/
def treeE8 : RTree :=
  (nd [1, 1, 1, 2, 2, 1, 1, 1]
    (nd [0, 1, 1, 1, 1, 1, 1, 0]
      (nd [0, 0, 1, 0, 0, 0, 0, 0]
        (nd [0, 0, 0, 0, 1, 1, 0, 0]
          (nd [0, 0, 0, 0, 0, 1, 0, 0]
            (nd [0, 0, 0, 0, 0, 0, 1, 0]
              (lf [0, 0, 0, 0, 0, 0, 0, 1])
              (lf [0, 0, 0, 0, 0, 0, 1, 1]))
            (nd [0, 0, 0, 0, 0, 1, 1, 1]
              (lf [0, 0, 0, 0, 0, 1, 1, 0])
              (lf [0, 0, 0, 0, 1, 0, 0, 0])))
          (nd [0, 0, 0, 1, 1, 0, 0, 0]
            (nd [0, 0, 0, 0, 1, 1, 1, 1]
              (lf [0, 0, 0, 0, 1, 1, 1, 0])
              (lf [0, 0, 0, 1, 0, 0, 0, 0]))
            (nd [0, 0, 0, 1, 1, 1, 1, 0]
              (lf [0, 0, 0, 1, 1, 1, 0, 0])
              (lf [0, 0, 0, 1, 1, 1, 1, 1]))))
        (nd [0, 1, 0, 1, 1, 0, 0, 0]
          (nd [0, 0, 1, 1, 1, 1, 1, 0]
            (nd [0, 0, 1, 1, 1, 0, 0, 0]
              (lf [0, 0, 1, 1, 0, 0, 0, 0])
              (lf [0, 0, 1, 1, 1, 1, 0, 0]))
            (nd [0, 1, 0, 0, 0, 0, 0, 0]
              (lf [0, 0, 1, 1, 1, 1, 1, 1])
              (lf [0, 1, 0, 1, 0, 0, 0, 0])))
          (nd [0, 1, 1, 1, 0, 0, 0, 0]
            (nd [0, 1, 0, 1, 1, 1, 1, 0]
              (lf [0, 1, 0, 1, 1, 1, 0, 0])
              (lf [0, 1, 0, 1, 1, 1, 1, 1]))
            (nd [0, 1, 1, 1, 1, 1, 0, 0]
              (lf [0, 1, 1, 1, 1, 0, 0, 0])
              .empty))))
      (nd [1, 0, 1, 1, 1, 0, 0, 0]
        (nd [0, 1, 1, 2, 2, 1, 1, 1]
          (nd [0, 1, 1, 2, 1, 1, 1, 0]
            (nd [0, 1, 1, 2, 1, 0, 0, 0]
              (lf [0, 1, 1, 1, 1, 1, 1, 1])
              (lf [0, 1, 1, 2, 1, 1, 0, 0]))
            (nd [0, 1, 1, 2, 2, 1, 0, 0]
              (lf [0, 1, 1, 2, 1, 1, 1, 1])
              (lf [0, 1, 1, 2, 2, 1, 1, 0])))
          (nd [1, 0, 0, 0, 0, 0, 0, 0]
            (nd [0, 1, 1, 2, 2, 2, 1, 1]
              (lf [0, 1, 1, 2, 2, 2, 1, 0])
              (lf [0, 1, 1, 2, 2, 2, 2, 1]))
            (nd [1, 0, 1, 1, 0, 0, 0, 0]
              (lf [1, 0, 1, 0, 0, 0, 0, 0])
              .empty)))
        (nd [1, 1, 1, 1, 1, 1, 1, 1]
          (nd [1, 1, 1, 1, 0, 0, 0, 0]
            (nd [1, 0, 1, 1, 1, 1, 1, 0]
              (lf [1, 0, 1, 1, 1, 1, 0, 0])
              (lf [1, 0, 1, 1, 1, 1, 1, 1]))
            (nd [1, 1, 1, 1, 1, 1, 0, 0]
              (lf [1, 1, 1, 1, 1, 0, 0, 0])
              (lf [1, 1, 1, 1, 1, 1, 1, 0])))
          (nd [1, 1, 1, 2, 1, 1, 1, 1]
            (nd [1, 1, 1, 2, 1, 1, 0, 0]
              (lf [1, 1, 1, 2, 1, 0, 0, 0])
              (lf [1, 1, 1, 2, 1, 1, 1, 0]))
            (nd [1, 1, 1, 2, 2, 1, 1, 0]
              (lf [1, 1, 1, 2, 2, 1, 0, 0])
              .empty)))))
    (nd [1, 2, 2, 3, 3, 2, 1, 0]
      (nd [1, 1, 2, 3, 2, 1, 1, 0]
        (nd [1, 1, 2, 2, 2, 1, 0, 0]
          (nd [1, 1, 2, 2, 1, 0, 0, 0]
            (nd [1, 1, 1, 2, 2, 2, 1, 1]
              (lf [1, 1, 1, 2, 2, 2, 1, 0])
              (lf [1, 1, 1, 2, 2, 2, 2, 1]))
            (nd [1, 1, 2, 2, 1, 1, 1, 0]
              (lf [1, 1, 2, 2, 1, 1, 0, 0])
              (lf [1, 1, 2, 2, 1, 1, 1, 1])))
          (nd [1, 1, 2, 2, 2, 2, 1, 1]
            (nd [1, 1, 2, 2, 2, 1, 1, 1]
              (lf [1, 1, 2, 2, 2, 1, 1, 0])
              (lf [1, 1, 2, 2, 2, 2, 1, 0]))
            (nd [1, 1, 2, 3, 2, 1, 0, 0]
              (lf [1, 1, 2, 2, 2, 2, 2, 1])
              .empty)))
        (nd [1, 1, 2, 3, 3, 3, 2, 1]
          (nd [1, 1, 2, 3, 2, 2, 2, 1]
            (nd [1, 1, 2, 3, 2, 2, 1, 0]
              (lf [1, 1, 2, 3, 2, 1, 1, 1])
              (lf [1, 1, 2, 3, 2, 2, 1, 1]))
            (nd [1, 1, 2, 3, 3, 2, 1, 1]
              (lf [1, 1, 2, 3, 3, 2, 1, 0])
              (lf [1, 1, 2, 3, 3, 2, 2, 1])))
          (nd [1, 2, 2, 3, 2, 2, 1, 0]
            (nd [1, 2, 2, 3, 2, 1, 1, 0]
              (lf [1, 2, 2, 3, 2, 1, 0, 0])
              (lf [1, 2, 2, 3, 2, 1, 1, 1]))
            (nd [1, 2, 2, 3, 2, 2, 2, 1]
              (lf [1, 2, 2, 3, 2, 2, 1, 1])
              .empty))))
      (nd [1, 3, 3, 5, 4, 3, 2, 1]
        (nd [1, 2, 2, 4, 4, 3, 2, 1]
          (nd [1, 2, 2, 4, 3, 2, 1, 0]
            (nd [1, 2, 2, 3, 3, 2, 2, 1]
              (lf [1, 2, 2, 3, 3, 2, 1, 1])
              (lf [1, 2, 2, 3, 3, 3, 2, 1]))
            (nd [1, 2, 2, 4, 3, 2, 2, 1]
              (lf [1, 2, 2, 4, 3, 2, 1, 1])
              (lf [1, 2, 2, 4, 3, 3, 2, 1])))
          (nd [1, 2, 3, 4, 3, 3, 2, 1]
            (nd [1, 2, 3, 4, 3, 2, 1, 1]
              (lf [1, 2, 3, 4, 3, 2, 1, 0])
              (lf [1, 2, 3, 4, 3, 2, 2, 1]))
            (nd [1, 2, 3, 5, 4, 3, 2, 1]
              (lf [1, 2, 3, 4, 4, 3, 2, 1])
              .empty)))
        (nd [2, 3, 3, 5, 4, 3, 2, 1]
          (nd [2, 2, 3, 4, 3, 3, 2, 1]
            (nd [2, 2, 3, 4, 3, 2, 1, 1]
              (lf [2, 2, 3, 4, 3, 2, 1, 0])
              (lf [2, 2, 3, 4, 3, 2, 2, 1]))
            (nd [2, 2, 3, 5, 4, 3, 2, 1]
              (lf [2, 2, 3, 4, 4, 3, 2, 1])
              (lf [2, 2, 4, 5, 4, 3, 2, 1])))
          (nd [2, 3, 4, 6, 5, 4, 2, 1]
            (nd [2, 3, 4, 6, 4, 3, 2, 1]
              (lf [2, 3, 4, 5, 4, 3, 2, 1])
              (lf [2, 3, 4, 6, 5, 3, 2, 1]))
            (nd [2, 3, 4, 6, 5, 4, 3, 2]
              (lf [2, 3, 4, 6, 5, 4, 3, 1])
              .empty))))))

/-- Kostant cascade roots (= coroots) of `E₈`: `23465432` followed by the `E₇` cascade
with a trailing `0` appended to each root. -/
def cascadeE8L : List (List ℤ) :=
  [2, 3, 4, 6, 5, 4, 3, 2] :: cascadeE7L.map (fun r => r ++ [0])

/-- Trivial opposition permutation of `E₈`. -/
def oppE8L : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

private theorem checkRootsE8 : checkRootsL cartanE8L 8 treeE8 = true := by decide
private theorem checkCascadeE8 : checkCascadeL cartanE8L treeE8 treeE8.toRoots cascadeE8L = true := by decide
private theorem nodupCascadeE8 : cascadeE8L.Nodup := by decide
private theorem checkW0E8 : checkW0L cartanE8L 8 treeE8 cascadeE8L oppE8L = true := by decide

private theorem posDefE8 :
    ∀ x : Fin 8 → ℤ, x ≠ 0 →
      0 < gramForm (fun i j => ofList 8 (cartanE8L.getD i.val []) j) (fun _ => 1) x x := by
  refine posDef_of_embed embedE8 4 (by omega) ?_ ?_
  · have hdot : ∀ i j : Fin 8,
        dotL (embedE8L.getD i.val []) (embedE8L.getD j.val []) =
          4 * (ofList 8 (cartanE8L.getD i.val []) j * 1) := by decide
    have hlen : ∀ i : Fin 8, (embedE8L.getD i.val []).length = 8 := by decide
    intro i j
    unfold embedE8
    rw [← dotL_eq_sum (hlen i) (hlen j)]
    exact hdot i j
  · intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    have h4 := hx 4; have h5 := hx 5; have h6 := hx 6; have h7 := hx 7
    have hval : ∀ i k : Fin 8, embedE8 i k = (embedE8L.getD i.val []).getD k.val 0 := fun _ _ => rfl
    simp only [Fin.sum_univ_eight, hval] at h0 h1 h2 h3 h4 h5 h6 h7
    norm_num [embedE8L] at h0 h1 h2 h3 h4 h5 h6 h7
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧
        x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 := by omega
    funext i; fin_cases i
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2.1
    · exact hz.2.2.2.1
    · exact hz.2.2.2.2.1
    · exact hz.2.2.2.2.2.1
    · exact hz.2.2.2.2.2.2.1
    · exact hz.2.2.2.2.2.2.2

/-- The `E₈` Cartan root system. -/
def typeE8 : CartanSystem 8 :=
  mkCartanSystem 8 cartanE8L (fun _ => 1)
    (fun _ => by omega)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    posDefE8
    treeE8 cascadeE8L oppE8L
    checkRootsE8 checkCascadeE8 nodupCascadeE8 checkW0E8

theorem typeE8_N : typeE8.N = 120 := by
  rw [typeE8, mkCartanSystem_N]; rfl

/-- Embed a `Fin 7 → ℤ` root vector into `Fin 8 → ℤ` by appending `0` in coordinate `7`. -/
def appendZeroE7 (v : Fin 7 → ℤ) : Fin 8 → ℤ :=
  fun i => if h : i.val < 7 then v ⟨i.val, h⟩ else 0

private theorem appendZeroE7_ofList {r : List ℤ} (hr : r.length = 7) :
    appendZeroE7 (ofList 7 r) = ofList 8 (r ++ [0]) := by
  funext i
  unfold appendZeroE7 ofList
  by_cases hi : i.val < 7
  · rw [dite_eq_left hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hr.symm ▸ hi)]
  · rw [dite_eq_right hi]
    have h7 : i.val = 7 := by have := i.isLt; omega
    simp [List.getD_eq_getElem?_getD, h7, hr]

/-- The roots orthogonal to the highest root `23465432` in `E₈` form the exact `E₇`
positive root system on the first 7 nodes (63 positive roots, with trailing `0` appended). -/
theorem typeE8_perp_eq_E7 :
    typeE8.posRoots.filter (fun b => typeE8.pair b (ofList 8 [2, 3, 4, 6, 5, 4, 3, 2]) = 0) =
      typeE7.posRoots.image appendZeroE7 := by
  have hL : treeE8.toRoots.filter (fun b => pairL cartanE8L b [2, 3, 4, 6, 5, 4, 3, 2] == 0) =
      treeE7.toRoots.map (fun r => r ++ [0]) := by decide
  have hlen7 : ∀ r ∈ treeE7.toRoots, r.length = 7 := by
    have : treeE7.toRoots.all (fun r => r.length == 7) = true := by decide
    intro r hr
    exact beq_iff_eq.mp (List.all_eq_true.mp this r hr)
  have hlen8 : ∀ r ∈ treeE8.toRoots, r.length = 8 := by
    have : treeE8.toRoots.all (fun r => r.length == 8) = true := by decide
    intro r hr
    exact beq_iff_eq.mp (List.all_eq_true.mp this r hr)
  have hC8 : cartanE8L.length = 8 := rfl
  have hC8r : ∀ row ∈ cartanE8L, row.length = 8 := by decide
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  change (x ∈ toFinsetOfList 8 treeE8.toRoots ∧
      cartanPair (fun i j => ofList 8 (cartanE8L.getD i.val []) j) x
        (ofList 8 [2, 3, 4, 6, 5, 4, 3, 2]) = 0) ↔
    ∃ a ∈ toFinsetOfList 7 treeE7.toRoots, appendZeroE7 a = x
  simp only [mem_toFinsetOfList]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hp⟩
    have hv8 := hlen8 v hv
    have hpL : pairL cartanE8L v [2, 3, 4, 6, 5, 4, 3, 2] = 0 := by
      rw [pairL_eq_cartanPair hC8 hC8r hv8 rfl]; exact hp
    have hv_filt : v ∈ treeE8.toRoots.filter (fun b => pairL cartanE8L b [2, 3, 4, 6, 5, 4, 3, 2] == 0) :=
      List.mem_filter.mpr ⟨hv, beq_iff_eq.mpr hpL⟩
    rw [hL] at hv_filt
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv_filt
    exact ⟨ofList 7 r, ⟨r, hr, rfl⟩, appendZeroE7_ofList (hlen7 r hr)⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have hr7 := hlen7 r hr
    rw [appendZeroE7_ofList hr7]
    have hmem : r ++ [0] ∈ treeE8.toRoots.filter (fun b => pairL cartanE8L b [2, 3, 4, 6, 5, 4, 3, 2] == 0) := by
      rw [hL]; exact List.mem_map_of_mem hr
    obtain ⟨hm8, hpB⟩ := List.mem_filter.mp hmem
    refine ⟨⟨r ++ [0], hm8, rfl⟩, ?_⟩
    rw [← pairL_eq_cartanPair hC8 hC8r (hlen8 _ hm8) rfl]
    exact beq_iff_eq.mp hpB

/-- The `E₈` cascade equals `{23465432}` together with the `E₇` cascade extended by `0`. -/
theorem typeE8_cascade_eq_insert_E7 :
    typeE8.cascade = insert (ofList 8 [2, 3, 4, 6, 5, 4, 3, 2]) (typeE7.cascade.image appendZeroE7) := by
  have hlen7 : ∀ r ∈ cascadeE7L, r.length = 7 := by decide
  ext x
  simp only [typeE8, typeE7, mkCartanSystem, toFinsetOfList, Finset.mem_insert, Finset.mem_image,
    List.mem_toFinset, List.mem_map, cascadeE8L]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb'
      exact Or.inr ⟨ofList 7 r, ⟨r, hr, rfl⟩, appendZeroE7_ofList (hlen7 r hr)⟩
  · rintro (rfl | ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
    · exact ⟨[2, 3, 4, 6, 5, 4, 3, 2], List.mem_cons_self, rfl⟩
    · exact ⟨r ++ [0], List.mem_cons_of_mem _ (List.mem_map_of_mem hr),
        (appendZeroE7_ofList (hlen7 r hr)).symm⟩

/-- Fundamental degrees of `E₈`: `d(ω) = (4, 8, 10, 14, 12, 8, 6, 2)`. -/
theorem typeE8_fundDegree (i : Fin 8) :
    typeE8.fundDegree i = ![4, 8, 10, 14, 12, 8, 6, 2] i := by
  rw [CartanSystem.fundDegree, typeE8, mkCartanSystem_η]
  fin_cases i <;> decide

/-- Fundamental heights of `E₈`: `h(ω) = (92, 136, 182, 270, 220, 168, 114, 58)`. -/
theorem typeE8_fundHeight (i : Fin 8) :
    typeE8.fundHeight i = ![92, 136, 182, 270, 220, 168, 114, 58] i := by
  rw [CartanSystem.fundHeight, typeE8, mkCartanSystem_twiceRho]
  cases htree : treeE8 with
  | empty => unfold treeE8 at htree; cases htree
  | node k v l r =>
    have hlen_all : ∀ p ∈ treeE8.toList, p.2.length = 8 := by
      have : treeE8.toList.all (fun p => p.2.length == 8) = true := by decide
      intro p hp; exact beq_iff_eq.mp (List.all_eq_true.mp this p hp)
    have hsplit : treeE8.toList.map Prod.snd =
        l.toList.map Prod.snd ++ (v :: r.toList.map Prod.snd) := by
      rw [htree]; simp [RTree.toList, List.map_append]
    have hlen1 : ∀ u ∈ l.toList.map Prod.snd, u.length = 8 := by
      intro u hu
      have : u ∈ treeE8.toList.map Prod.snd := by rw [hsplit]; exact List.mem_append_left _ hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
      exact hlen_all p hp
    have hlen2 : ∀ u ∈ v :: r.toList.map Prod.snd, u.length = 8 := by
      intro u hu
      have : u ∈ treeE8.toList.map Prod.snd := by rw [hsplit]; exact List.mem_append_right _ hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
      exact hlen_all p hp
    have hlen12 : ∀ u ∈ l.toList.map Prod.snd ++ (v :: r.toList.map Prod.snd), u.length = 8 := by
      intro u hu; rcases List.mem_append.mp hu with h | h
      · exact hlen1 u h
      · exact hlen2 u h
    have hsum_eq : ofList 8 (sumVecsL 8 (treeE8.toList.map Prod.snd)) =
        ofList 8 (sumVecsL 8 (l.toList.map Prod.snd)) +
        ofList 8 (sumVecsL 8 (v :: r.toList.map Prod.snd)) := by
      rw [hsplit, (sumVecsL_eq _ hlen12).2, List.map_append, List.sum_append,
        ← (sumVecsL_eq _ hlen1).2, ← (sumVecsL_eq _ hlen2).2]
    rw [← htree, hsum_eq, Pi.add_apply]
    unfold treeE8 at htree
    injection htree with _ hv hl hr
    subst hv hl hr
    fin_cases i <;> decide

/-- Opposition on `E₈` is trivial. -/
theorem typeE8_opp (i : Fin 8) : typeE8.opp i = i := by
  fin_cases i <;> rfl

end
end CharTwo.DegreeTable
