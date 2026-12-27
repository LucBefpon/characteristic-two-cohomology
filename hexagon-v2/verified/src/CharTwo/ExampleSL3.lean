import CharTwo.ExampleSL3Multiplication

/-!
# Example `ex:sl3` and Remark `rem:slthree` for `SL₃` in characteristic two

This top-level module collects the complete formalization of both `SL₃` results
from `inputs/source/degrees.tex` (`ex:sl3`, lines 183–207) and
`inputs/source/orbits.tex` (`rem:slthree`, lines 85–91):

1. `SL₃` over any characteristic-two field `K` is a noncommutative connected
   reductive affine algebraic group (`reductive`), with `Lie(SL₃) ≃ sl₃(K)`
   and restricted square equal to the matrix square (`lieEquiv`, `lie_rsq`).
2. A traceless `3 × 3` matrix over any field satisfies `z² = 0` iff `rank z ≤ 1`
   iff all `2 × 2` minors vanish iff `z = x yᵀ` with `yᵀ x = 0` (`sl3_sq_zero_tfae`).
3. The coordinate ring of the reduced restricted nullcone `(group K).Cone` is
   isomorphic as a graded `K`-algebra to the normal diagonal subalgebra
   `Diag = ⨁_{a ≥ 0} R_{a,a}` of `R₆ = K[x₀,x₁,x₂,y₀,y₁,y₂]/(x₀y₀+x₁y₁+x₂y₂)`
   via `z_{ij} ↦ x_i y_j`, with `dim R_{a,a} = C(a+2, 2)² - C(a+1, 2)² = (a + 1)³`.
4. Over an algebraically closed field `K` of characteristic two:
   - The standard flag has root system `A₂`, cascade `K = {α₁ + α₂}` (`N = 3`,
     `r = 1`, `D = 4`), `t₀ = 1`, defect **`f = 0`**, `Λ = {a • (ω₁ + ω₂) | a ∈ ℕ}`,
     and vanishing odd cohomology (`Hq (2a+1) = ⊥`, `FirstExtq (2a+1) = ⊥`).
   - Remark `rem:slthree`: for `X = E_{31}`, `φ(g) = (g X g⁻¹)_{21}` is a nonzero
     regular function in `R_X = k[SL₃]^{J_X}` of left torus weight `α₁`, while
     `w₀ α₁ = -α₂ ≠ -α₁` so `α₁ ∉ Γ`.
   - Example `ex:sl3`: by `cor:squares` (`f = 0` and normality of `k[N_{SL₃}]`),
     `H_{SL₃} = k[N_{SL₃}]²`, generated in degree `2` by `z_{ij}²`, with
     multiplication identified via `Untwist H ≃ₐ[K] Untwist FirstExt ≃ₐ[K] Diag`
     and `dim H⁰(SL₃/B, a(ω₁ + ω₂)) = (a + 1)³` via Theorem B.
-/

namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false

open AffineGroup CharTwo.Lattice

variable (K : Type) [Field K] [CharP K 2]

/-- The field-independent half of the `SL₃` formalization (any char-2 field `K`). -/
theorem exampleSL3_anyField :
    (∃ x y : (group K).Point K, x * y ≠ y * x) ∧
    (group K).Reductive ∧
    (group K).EvaluationAndSymbols (reductive K).smooth ∧
    Module.finrank K (group K).lie = 8 ∧
    IsDomain (group K).Cone ∧
    IsIntegrallyClosed (group K).Cone ∧
    IsDomain (R6 K) ∧
    IsIntegrallyClosed (R6 K) ∧
    IsIntegrallyClosed (Diag K) ∧
    (∀ i j : Fin 3, (coneIso K (coneEntry K i j)).val = rx K i * ry K j) ∧
    (∀ a x, coneIso K x ∈ DiagPiece K a ↔ x ∈ (group K).coneDegree a) ∧
    (∀ a : ℕ, Module.finrank K (RPiece K a a) =
      Nat.choose (a + 2) 2 ^ 2 - Nat.choose (a + 1) 2 ^ 2) ∧
    (∀ a : ℕ, Module.finrank K (RPiece K a a) = (a + 1) ^ 3) ∧
    (∀ a : ℕ, Module.finrank K ((group K).coneDegree a) = (a + 1) ^ 3) :=
  ⟨noncommutative K, reductive K, theoremA K, lie_dimension K,
   cone_domain K, cone_normal K, R6_domain K, R6_normal K, Diag_normal K,
   coneIso_entry K, coneIso_graded K,
   finrank_RPiece_choose K, finrank_RPiece K, finrank_coneDegree K⟩

/-- Complete formalization of Example `ex:sl3` and Remark `rem:slthree` over an
algebraically closed field `K` of characteristic two. -/
theorem exampleSL3 [IsAlgClosed K] :
    -- 1. Reductivity and root datum A₂ with cascade {α₁ + α₂} and defect f = 0
    (group K).Reductive ∧
    (stdData K).roots = {α₁, α₂, α₁₂} ∧
    (stdData K).cascade = {α₁₂} ∧
    (stdData K).N = 3 ∧
    (stdData K).r = 1 ∧
    (stdData K).D = 4 ∧
    (stdData K).t₀ = 1 ∧
    (stdData K).f = 0 ∧
    (∀ x, x ∈ (stdData K).Λ ↔ ∃ a : ℕ, x = a • (ω₁ + ω₂)) ∧
    -- 2. Remark `rem:slthree`: φ ∈ R_X, φ ≠ 0, left weight α₁, w₀ α₁ = -α₂, α₁ ∉ Γ
    (φ K ∈ ((group K).coneAction (reductive K).smooth).reducedRight
      (coneEval (X_lie K) (X_rsq K)) ∧
     φ K ≠ 0 ∧
     (∀ t : TorusPoints K 2,
       (group K).regularL ((stdTorus K).τ t) (φ K) = (character α₁ t : K) • φ K) ∧
     (stdData K).w₀ α₁ = -α₂ ∧
     α₁ ∉ (stdData K).Γ) ∧
    -- 3. Normality and graded isomorphism `Cone ≃ₐ[K] Diag`
    IsIntegrallyClosed (group K).Cone ∧
    (∀ i j : Fin 3, (coneIso K (coneEntry K i j)).val = rx K i * ry K j) ∧
    (∀ a x, coneIso K x ∈ DiagPiece K a ↔ x ∈ (group K).coneDegree a) ∧
    -- 4. `cor:squares`: `H_{SL₃} = k[N_{SL₃}]²`, generated in degree 2 by `z_{ij}²`
    ((group K).coneAction (reductive K).smooth).firstInvariants = squares K (group K).Cone ∧
    (group K).evalH.range = squares K (group K).Cone ∧
    squares K (group K).Cone =
      Algebra.adjoin K (Set.range fun p : Fin 3 × Fin 3 => coneEntry K p.1 p.2 ^ 2) ∧
    (∀ i j : Fin 3, coneEntry K i j ^ 2 ∈ (group K).coneDegree 2) ∧
    -- 5. Graded multiplication via `Diag`, Hilbert series `(a+1)³`, Theorem B, odd vanishing
    (∀ a x, extUntwistDiag K x ∈ DiagPiece K a ↔ x ∈ Untwist.sub ((group K).FirstExtq (2 * a))) ∧
    (∀ a x, cupUntwistDiag K x ∈ DiagPiece K a ↔ x ∈ Untwist.sub ((group K).Hq (2 * a))) ∧
    (∀ a : ℕ, Module.finrank K (RPiece K a a) =
      Nat.choose (a + 2) 2 ^ 2 - Nat.choose (a + 1) 2 ^ 2 ∧
      Module.finrank K (RPiece K a a) = (a + 1) ^ 3) ∧
    (∀ a : ℕ, Module.finrank K ((stdData K).nabla (a • (ω₁ + ω₂))) = (a + 1) ^ 3) ∧
    (∀ a : ℕ, (group K).Hq (2 * a + 1) = ⊥ ∧ (group K).FirstExtq (2 * a + 1) = ⊥) :=
  ⟨reductive K, rfl, rfl, stdData_N K, stdData_r K,
   stdData_D K, stdData_t₀ K, stdData_f K, stdData_mem_Λ K,
   remark_slthree K,
   cone_normal K, coneIso_entry K, coneIso_graded K,
   firstInvariants_eq_squares K, evalH_range_eq_squares K,
   squares_cone_eq_adjoin_entries K, coneEntry_sq_mem_coneDegree K,
   extUntwistDiag_graded K, cupUntwistDiag_graded K,
   fun a => ⟨finrank_RPiece_choose K a, finrank_RPiece K a⟩,
   finrank_nabla K, odd_cohomology_vanish K⟩

end
end CharTwo.SL3
