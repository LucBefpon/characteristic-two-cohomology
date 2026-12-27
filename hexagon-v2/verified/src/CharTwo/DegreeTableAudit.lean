import CharTwo.DegreeTableClassical
import CharTwo.DegreeTableG2
import CharTwo.DegreeTableF4
import CharTwo.DegreeTableE6
import CharTwo.DegreeTableE7
import CharTwo.DegreeTableE8
import CharTwo.DegreeTableE7Example

/-!
# Degree Tables Umbrella & Axiom Audit (`inputs/source/degrees.tex` & `introduction.tex`)

Bundles all classical and exceptional degree tables, the `SL₄` height-12 illustration,
the `B_{4j+1}` first odd cohomology threshold, the exceptional `eq:exceptional` table
(`G₂, F₄, E₆, E₇, E₈`), and the `E₇` example into `CharTwo.DegreeTable.degreeTables`,
and prints axioms on every main declaration.
-/

namespace CharTwo.DegreeTable
section

set_option autoImplicit false

/-- Master umbrella theorem summarizing all classical and exceptional degree tables
(`inputs/source/degrees.tex` and `inputs/source/introduction.tex`). -/
theorem degreeTables :
    -- Classical families: A_{m-1}, SL_4, C_n, B_n, B_{4j+1}, D_n
    ((∀ (m : ℕ), 2 ≤ m → ∀ (i : Fin (m - 1)),
        (typeA (m - 1)).fundDegree i = (min (i.val + 1) (m - 1 - i.val) : ℤ) ∧
        ((typeA (m - 1)).opp i).val = m - 2 - i.val) ∧
      (∀ c : Fin 3 → ℕ, (typeA 3).DomSelfDual c →
        ((typeA 3).weightHeight (fun i => (c i : ℤ)) = 12 ↔
          (c 0 = 2 ∧ c 1 = 0 ∧ c 2 = 2 ∧ (typeA 3).weightDegree (fun i => (c i : ℤ)) = 4) ∨
          (c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0 ∧ (typeA 3).weightDegree (fun i => (c i : ℤ)) = 6))) ∧
      (∀ (n : ℕ) (i : Fin n),
        (typeC n).fundDegree i = (i.val + 1 : ℤ) ∧ (typeC n).opp i = i) ∧
      (∀ (n : ℕ) (i : Fin n),
        (typeB n).fundDegree i =
          (if i.val + 1 < n then (2 * (i.val / 2 + 1) : ℤ) else ((n + 1) / 2 : ℤ)) ∧
        (typeB n).opp i = i) ∧
      (∀ (j : ℕ), 1 ≤ j →
        (∀ (c : Fin (4 * j + 1) → ℕ) (q : ℕ), Odd q → q < 2 * j + 1 →
          (∑ i : Fin (4 * j + 1), (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i) ≠ q) ∧
        (∀ c : Fin (4 * j + 1) → ℕ,
          (∑ i : Fin (4 * j + 1), (c i : ℤ) * (typeB (4 * j + 1)).fundDegree i) = (2 * j + 1 : ℤ) ↔
            c = fun i => if i = ⟨4 * j, by omega⟩ then 1 else 0)) ∧
      (∀ (n : ℕ) (hn : 3 ≤ n),
        (∀ i : Fin n,
          (typeD n hn).fundDegree i =
            if i.val + 2 < n then (2 * (i.val / 2 + 1) : ℤ) else (n / 2 : ℤ)) ∧
        (∀ i : Fin n, i.val + 2 < n → (typeD n hn).opp i = i) ∧
        (Even n → ∀ i : Fin n, (typeD n hn).opp i = i) ∧
        (Odd n →
          (typeD n hn).opp ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ ∧
          (typeD n hn).opp ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩))) ∧
    -- Exceptional table (eq:exceptional): G2, F4, E6, E7, E8
    (typeG2.N = 6 ∧ (∀ i : Fin 2, typeG2.fundDegree i = ![2, 2] i) ∧ (∀ i, typeG2.opp i = i)) ∧
    (typeF4.N = 24 ∧ (∀ i : Fin 4, typeF4.fundDegree i = ![2, 6, 4, 2] i) ∧ (∀ i, typeF4.opp i = i)) ∧
    (typeE6.N = 36 ∧ (∀ i : Fin 6, typeE6.fundDegree i = ![2, 2, 4, 6, 4, 2] i) ∧
      typeE6.opp 0 = 5 ∧ typeE6.opp 1 = 1 ∧ typeE6.opp 2 = 4 ∧
      typeE6.opp 3 = 3 ∧ typeE6.opp 4 = 2 ∧ typeE6.opp 5 = 0 ∧ typeE6.orbitCount = 4) ∧
    (typeE7.N = 63 ∧ (∀ i : Fin 7, typeE7.fundDegree i = ![2, 5, 6, 8, 7, 4, 3] i) ∧
      (∀ i, typeE7.opp i = i)) ∧
    (typeE8.N = 120 ∧ (∀ i : Fin 8, typeE8.fundDegree i = ![4, 8, 10, 14, 12, 8, 6, 2] i) ∧
      (∀ i, typeE8.opp i = i) ∧
      typeE8.posRoots.filter (fun b => typeE8.pair b (ofList 8 [2, 3, 4, 6, 5, 4, 3, 2]) = 0) =
        typeE7.posRoots.image appendZeroE7) ∧
    -- Type E7 example: degree 1 vanishing, unique degree 3 weight ω_7, Weyl dim 56, odd height 27
    ((∀ c : Fin 7 → ℕ, (∑ i : Fin 7, (c i : ℤ) * typeE7.fundDegree i) ≠ 1) ∧
      (∀ c : Fin 7 → ℕ, (∑ i : Fin 7, (c i : ℤ) * typeE7.fundDegree i) = 3 ↔
        c = fun i => if i = 6 then 1 else 0) ∧
      (∏ α ∈ typeE7.posRoots,
        (((coordSum (typeE7.coroot α) + (typeE7.coroot α) 6 : ℤ) : ℚ) /
         ((coordSum (typeE7.coroot α) : ℤ) : ℚ))) =
        (10 * 14 * 18 : ℚ) / (1 * 5 * 9) ∧
      (∏ α ∈ typeE7.posRoots,
        (((coordSum (typeE7.coroot α) + (typeE7.coroot α) 6 : ℤ) : ℚ) /
         ((coordSum (typeE7.coroot α) : ℤ) : ℚ))) = 56 ∧
      typeE7.fundHeight 6 = 27) :=
  ⟨classicalDegreeTables,
   ⟨typeG2_N, typeG2_fundDegree, typeG2_opp⟩,
   ⟨typeF4_N, typeF4_fundDegree, typeF4_opp⟩,
   ⟨typeE6_N, typeE6_fundDegree, typeE6_opp.1, typeE6_opp.2.1, typeE6_opp.2.2.1,
     typeE6_opp.2.2.2.1, typeE6_opp.2.2.2.2.1, typeE6_opp.2.2.2.2.2, typeE6_orbitCount⟩,
   ⟨typeE7_N, typeE7_fundDegree, typeE7_opp⟩,
   ⟨typeE8_N, typeE8_fundDegree, typeE8_opp, typeE8_perp_eq_E7⟩,
   ⟨e7_no_degree_one, e7_unique_degree_three, e7_weyl_dim_product.1, e7_weyl_dim_product.2,
     by rw [typeE7_fundHeight]; rfl⟩⟩

end
end CharTwo.DegreeTable

-- Axiom audit on the umbrella theorem and every main declaration
#print axioms CharTwo.DegreeTable.degreeTables
#print axioms CharTwo.DegreeTable.classicalDegreeTables
#print axioms CharTwo.DegreeTable.CartanSystem.ReflClosed.cascade_iff_componentCascade
#print axioms CharTwo.DegreeTable.CartanSystem.cascade_unique
#print axioms CharTwo.DegreeTable.HasType.cascade_eq
#print axioms CharTwo.DegreeTable.HasType.degree_eq
#print axioms CharTwo.DegreeTable.HasType.height_eq
#print axioms CharTwo.DegreeTable.SimplyConnected.degree_omega
#print axioms CharTwo.DegreeTable.SimplyConnected.ext_degree_support
#print axioms CharTwo.DegreeTable.SimplyConnected.cup_degree_support
#print axioms CharTwo.DegreeTable.IsAdjoint.odd_vanish
#print axioms CharTwo.DegreeTable.unique_weight_ext_iso
#print axioms CharTwo.DegreeTable.unique_weight_cup_iso
#print axioms CharTwo.DegreeTable.typeA_fundDegree
#print axioms CharTwo.DegreeTable.sl4_selfDual_height_degree
#print axioms CharTwo.DegreeTable.sl4_height_twelve_solutions
#print axioms CharTwo.DegreeTable.sl4_group_height_twelve
#print axioms CharTwo.DegreeTable.typeC_fundDegree
#print axioms CharTwo.DegreeTable.typeB_fundDegree
#print axioms CharTwo.DegreeTable.typeB_4j1_odd_threshold
#print axioms CharTwo.DegreeTable.typeB_4j1_first_odd_cohomology
#print axioms CharTwo.DegreeTable.typeD_fundDegree
#print axioms CharTwo.DegreeTable.typeD_opp
#print axioms CharTwo.DegreeTable.typeG2_N
#print axioms CharTwo.DegreeTable.typeG2_cascade_coroots
#print axioms CharTwo.DegreeTable.typeG2_fundDegree
#print axioms CharTwo.DegreeTable.typeF4_N
#print axioms CharTwo.DegreeTable.typeF4_cascade_roots
#print axioms CharTwo.DegreeTable.typeF4_cascade_coroots
#print axioms CharTwo.DegreeTable.typeF4_fundDegree
#print axioms CharTwo.DegreeTable.typeE6_N
#print axioms CharTwo.DegreeTable.typeE6_cascade_coroots
#print axioms CharTwo.DegreeTable.typeE6_perp_subsystems
#print axioms CharTwo.DegreeTable.typeE6_fundDegree
#print axioms CharTwo.DegreeTable.typeE6_opp
#print axioms CharTwo.DegreeTable.typeE7_N
#print axioms CharTwo.DegreeTable.typeE7_cascade_coroots
#print axioms CharTwo.DegreeTable.typeE7_fundDegree
#print axioms CharTwo.DegreeTable.typeE7_fundHeight
#print axioms CharTwo.DegreeTable.typeE8_N
#print axioms CharTwo.DegreeTable.typeE8_perp_eq_E7
#print axioms CharTwo.DegreeTable.typeE8_cascade_eq_insert_E7
#print axioms CharTwo.DegreeTable.typeE8_fundDegree
#print axioms CharTwo.DegreeTable.e7_no_degree_one
#print axioms CharTwo.DegreeTable.e7_unique_degree_three
#print axioms CharTwo.DegreeTable.e7_weyl_dim_product
#print axioms CharTwo.DegreeTable.e7_simply_connected_example
#print axioms CharTwo.DegreeTable.e7_adjoint_parity_exclusion
