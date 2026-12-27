import CharTwo.ExampleSp4Lie
import CharTwo.BarGroup

/-!
# Explicit cocycles and Plücker relations for `Sp₄`

We define the 4 degree-1 cocycles `v_i = Z_{ii}` and 6 degree-2 cocycles
`p_{ij} = Z_{ii} Z_{jj} + Z_{ij}^2` in `(group K).polyD.cycles`, prove all
10 are cycles, and exhibit explicit coboundaries in `(group K).polyD` for:
- the linear relation `p_{01} + p_{23} = d(Z_{01} + Z_{23})`,
- the four cubic Plücker relations `v_i p_{jl} + v_j p_{il} + v_l p_{ij} = 0`,
- the quartic Plücker relation `p_{01} p_{23} + p_{02} p_{13} + p_{03} p_{12} = 0`.
We also record the exact homogeneous degrees in `(group K).Hq` and `(group K).FirstExtq`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup MvPolynomial

variable (K : Type) [Field K] [CharP K 2]

/-- The degree-1 cochain `v_i = Z_{ii}`. -/
def vPoly (i : Fin 4) : (group K).Q := Z K i i

/-- The degree-2 cochain `p_{ij} = Z_{ii} Z_{jj} + Z_{ij}^2`. -/
def pPoly (i j : Fin 4) : (group K).Q := Z K i i * Z K j j + Z K i j ^ 2

theorem pPoly_symm (i j : Fin 4) : pPoly K i j = pPoly K j i := by
  rw [pPoly, pPoly, mul_comm (Z K i i), Z_symm K i j]

theorem pPoly_diag (i : Fin 4) : pPoly K i i = 0 := by
  rw [pPoly, pow_two, add_self_alg K]

theorem d_vPoly (i : Fin 4) : (group K).polyD.d (vPoly K i) = 0 :=
  d_Z_diag K i

theorem d_sq (x : (group K).Q) : (group K).polyD.d (x ^ 2) = 0 := by
  rw [pow_two, Differential.product, add_self_alg K]

theorem d_pPoly (i j : Fin 4) : (group K).polyD.d (pPoly K i j) = 0 := by
  rw [pPoly, map_add, Differential.product, d_Z_diag, d_Z_diag, d_sq]
  simp

/-- Cycle representative of `v_i` in `(group K).polyD.cycles`. -/
def vCycle (i : Fin 4) : (group K).polyD.cycles := ⟨vPoly K i, d_vPoly K i⟩

/-- Cycle representative of `p_{ij}` in `(group K).polyD.cycles`. -/
def pCycle (i j : Fin 4) : (group K).polyD.cycles := ⟨pPoly K i j, d_pPoly K i j⟩

/-- Cohomology class `[v_i]` in `(group K).polyD.H`. -/
def vCls (i : Fin 4) : (group K).polyD.H := (group K).polyD.cls (vCycle K i)

/-- Cohomology class `[p_{ij}]` in `(group K).polyD.H`. -/
def pCls (i j : Fin 4) : (group K).polyD.H := (group K).polyD.cls (pCycle K i j)

theorem pCls_symm (i j : Fin 4) : pCls K i j = pCls K j i :=
  congrArg (group K).polyD.cls (Subtype.ext (pPoly_symm K i j))

theorem pCls_diag (i : Fin 4) : pCls K i i = 0 := by
  have h : pCycle K i i = 0 := Subtype.ext (pPoly_diag K i)
  rw [pCls, h, map_zero]

/-- Explicit values of `d(Z_{ij})` for the 6 off-diagonal pairs. -/
private theorem d_Z01 :
    (group K).polyD.d (Z K 0 1) =
      Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2 + Z K 0 2 * Z K 1 3 + Z K 0 3 * Z K 1 2 := by
  rw [d_Z, Fin.sum_univ_four]
  simp only [swap, Z_symm K 3 1, Z_symm K 2 1, pow_two]

private theorem d_Z02 :
    (group K).polyD.d (Z K 0 2) =
      Z K 0 0 * Z K 1 2 + Z K 0 1 * Z K 0 2 + Z K 0 2 * Z K 2 3 + Z K 0 3 * Z K 2 2 := by
  rw [d_Z, Fin.sum_univ_four]
  simp only [swap, Z_symm K 3 2]

private theorem d_Z03 :
    (group K).polyD.d (Z K 0 3) =
      Z K 0 0 * Z K 1 3 + Z K 0 1 * Z K 0 3 + Z K 0 2 * Z K 3 3 + Z K 0 3 * Z K 2 3 := by
  rw [d_Z, Fin.sum_univ_four]
  simp only [swap]

private theorem d_Z12 :
    (group K).polyD.d (Z K 1 2) =
      Z K 0 1 * Z K 1 2 + Z K 1 1 * Z K 0 2 + Z K 1 2 * Z K 2 3 + Z K 1 3 * Z K 2 2 := by
  rw [d_Z, Fin.sum_univ_four]
  simp only [swap, Z_symm K 1 0, Z_symm K 3 2]

private theorem d_Z13 :
    (group K).polyD.d (Z K 1 3) =
      Z K 0 1 * Z K 1 3 + Z K 1 1 * Z K 0 3 + Z K 1 2 * Z K 3 3 + Z K 1 3 * Z K 2 3 := by
  rw [d_Z, Fin.sum_univ_four]
  simp only [swap, Z_symm K 1 0]

private theorem d_Z23 :
    (group K).polyD.d (Z K 2 3) =
      Z K 0 2 * Z K 1 3 + Z K 1 2 * Z K 0 3 + Z K 2 2 * Z K 3 3 + Z K 2 3 ^ 2 := by
  rw [d_Z, Fin.sum_univ_four]
  simp only [swap, Z_symm K 2 0, Z_symm K 2 1, pow_two]

private theorem d_lin_rel :
    (group K).polyD.d (Z K 0 1 + Z K 2 3) = pPoly K 0 1 + pPoly K 2 3 := by
  rw [map_add, d_Z01, d_Z23, pPoly, pPoly]
  have h :
      (Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2 + Z K 0 2 * Z K 1 3 + Z K 0 3 * Z K 1 2) +
      (Z K 0 2 * Z K 1 3 + Z K 1 2 * Z K 0 3 + Z K 2 2 * Z K 3 3 + Z K 2 3 ^ 2) =
      (Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2) + (Z K 2 2 * Z K 3 3 + Z K 2 3 ^ 2) +
      ((Z K 0 2 * Z K 1 3 + Z K 0 3 * Z K 1 2) + (Z K 0 2 * Z K 1 3 + Z K 0 3 * Z K 1 2)) := by
    ring
  rw [h, add_self_alg K, add_zero]

theorem pCls_01_eq_23 : pCls K 0 1 = pCls K 2 3 := by
  rw [pCls, pCls, Differential.cls_eq_iff]
  refine ⟨Z K 0 1 + Z K 2 3, ?_⟩
  rw [d_lin_rel, sub_eq_add_alg K]
  rfl

private theorem d_cubic_012 :
    (group K).polyD.d (Z K 0 2 * Z K 1 2 + Z K 2 2 * Z K 0 1) =
      vPoly K 0 * pPoly K 1 2 + vPoly K 1 * pPoly K 0 2 + vPoly K 2 * pPoly K 0 1 := by
  rw [map_add, Differential.product, Differential.product, d_Z02, d_Z12, d_Z01, d_Z_diag,
    vPoly, vPoly, vPoly, pPoly, pPoly, pPoly]
  have h :
      (Z K 0 2 * (Z K 0 1 * Z K 1 2 + Z K 1 1 * Z K 0 2 + Z K 1 2 * Z K 2 3 + Z K 1 3 * Z K 2 2) +
       Z K 1 2 * (Z K 0 0 * Z K 1 2 + Z K 0 1 * Z K 0 2 + Z K 0 2 * Z K 2 3 + Z K 0 3 * Z K 2 2)) +
      (Z K 2 2 * (Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2 + Z K 0 2 * Z K 1 3 + Z K 0 3 * Z K 1 2) +
       Z K 0 1 * 0) =
      (Z K 0 0 * (Z K 1 1 * Z K 2 2 + Z K 1 2 ^ 2) +
       Z K 1 1 * (Z K 0 0 * Z K 2 2 + Z K 0 2 ^ 2) +
       Z K 2 2 * (Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2)) +
      ((Z K 0 1 * Z K 0 2 * Z K 1 2 + Z K 0 2 * Z K 1 2 * Z K 2 3 + Z K 0 2 * Z K 1 3 * Z K 2 2 +
        Z K 0 3 * Z K 1 2 * Z K 2 2 - Z K 0 0 * Z K 1 1 * Z K 2 2) +
       (Z K 0 1 * Z K 0 2 * Z K 1 2 + Z K 0 2 * Z K 1 2 * Z K 2 3 + Z K 0 2 * Z K 1 3 * Z K 2 2 +
        Z K 0 3 * Z K 1 2 * Z K 2 2 - Z K 0 0 * Z K 1 1 * Z K 2 2)) := by ring
  rw [h, add_self_alg K, add_zero]

private theorem d_cubic_013 :
    (group K).polyD.d (Z K 0 3 * Z K 1 3 + Z K 3 3 * Z K 0 1) =
      vPoly K 0 * pPoly K 1 3 + vPoly K 1 * pPoly K 0 3 + vPoly K 3 * pPoly K 0 1 := by
  rw [map_add, Differential.product, Differential.product, d_Z03, d_Z13, d_Z01, d_Z_diag,
    vPoly, vPoly, vPoly, pPoly, pPoly, pPoly]
  have h :
      (Z K 0 3 * (Z K 0 1 * Z K 1 3 + Z K 1 1 * Z K 0 3 + Z K 1 2 * Z K 3 3 + Z K 1 3 * Z K 2 3) +
       Z K 1 3 * (Z K 0 0 * Z K 1 3 + Z K 0 1 * Z K 0 3 + Z K 0 2 * Z K 3 3 + Z K 0 3 * Z K 2 3)) +
      (Z K 3 3 * (Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2 + Z K 0 2 * Z K 1 3 + Z K 0 3 * Z K 1 2) +
       Z K 0 1 * 0) =
      (Z K 0 0 * (Z K 1 1 * Z K 3 3 + Z K 1 3 ^ 2) +
       Z K 1 1 * (Z K 0 0 * Z K 3 3 + Z K 0 3 ^ 2) +
       Z K 3 3 * (Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2)) +
      ((Z K 0 1 * Z K 0 3 * Z K 1 3 + Z K 0 3 * Z K 1 3 * Z K 2 3 + Z K 0 2 * Z K 1 3 * Z K 3 3 +
        Z K 0 3 * Z K 1 2 * Z K 3 3 - Z K 0 0 * Z K 1 1 * Z K 3 3) +
       (Z K 0 1 * Z K 0 3 * Z K 1 3 + Z K 0 3 * Z K 1 3 * Z K 2 3 + Z K 0 2 * Z K 1 3 * Z K 3 3 +
        Z K 0 3 * Z K 1 2 * Z K 3 3 - Z K 0 0 * Z K 1 1 * Z K 3 3)) := by ring
  rw [h, add_self_alg K, add_zero]

private theorem d_cubic_023 :
    (group K).polyD.d (Z K 0 0 * Z K 2 3 + Z K 0 2 * Z K 0 3) =
      vPoly K 0 * pPoly K 2 3 + vPoly K 2 * pPoly K 0 3 + vPoly K 3 * pPoly K 0 2 := by
  rw [map_add, Differential.product, Differential.product, d_Z23, d_Z02, d_Z03, d_Z_diag,
    vPoly, vPoly, vPoly, pPoly, pPoly, pPoly]
  have h :
      (Z K 0 0 * (Z K 0 2 * Z K 1 3 + Z K 1 2 * Z K 0 3 + Z K 2 2 * Z K 3 3 + Z K 2 3 ^ 2) +
       Z K 2 3 * 0) +
      (Z K 0 2 * (Z K 0 0 * Z K 1 3 + Z K 0 1 * Z K 0 3 + Z K 0 2 * Z K 3 3 + Z K 0 3 * Z K 2 3) +
       Z K 0 3 * (Z K 0 0 * Z K 1 2 + Z K 0 1 * Z K 0 2 + Z K 0 2 * Z K 2 3 + Z K 0 3 * Z K 2 2)) =
      (Z K 0 0 * (Z K 2 2 * Z K 3 3 + Z K 2 3 ^ 2) +
       Z K 2 2 * (Z K 0 0 * Z K 3 3 + Z K 0 3 ^ 2) +
       Z K 3 3 * (Z K 0 0 * Z K 2 2 + Z K 0 2 ^ 2)) +
      ((Z K 0 0 * Z K 0 2 * Z K 1 3 + Z K 0 0 * Z K 0 3 * Z K 1 2 + Z K 0 1 * Z K 0 2 * Z K 0 3 +
        Z K 0 2 * Z K 0 3 * Z K 2 3 - Z K 0 0 * Z K 2 2 * Z K 3 3) +
       (Z K 0 0 * Z K 0 2 * Z K 1 3 + Z K 0 0 * Z K 0 3 * Z K 1 2 + Z K 0 1 * Z K 0 2 * Z K 0 3 +
        Z K 0 2 * Z K 0 3 * Z K 2 3 - Z K 0 0 * Z K 2 2 * Z K 3 3)) := by ring
  rw [h, add_self_alg K, add_zero]

private theorem d_cubic_123 :
    (group K).polyD.d (Z K 1 1 * Z K 2 3 + Z K 1 2 * Z K 1 3) =
      vPoly K 1 * pPoly K 2 3 + vPoly K 2 * pPoly K 1 3 + vPoly K 3 * pPoly K 1 2 := by
  rw [map_add, Differential.product, Differential.product, d_Z23, d_Z12, d_Z13, d_Z_diag,
    vPoly, vPoly, vPoly, pPoly, pPoly, pPoly]
  have h :
      (Z K 1 1 * (Z K 0 2 * Z K 1 3 + Z K 1 2 * Z K 0 3 + Z K 2 2 * Z K 3 3 + Z K 2 3 ^ 2) +
       Z K 2 3 * 0) +
      (Z K 1 2 * (Z K 0 1 * Z K 1 3 + Z K 1 1 * Z K 0 3 + Z K 1 2 * Z K 3 3 + Z K 1 3 * Z K 2 3) +
       Z K 1 3 * (Z K 0 1 * Z K 1 2 + Z K 1 1 * Z K 0 2 + Z K 1 2 * Z K 2 3 + Z K 1 3 * Z K 2 2)) =
      (Z K 1 1 * (Z K 2 2 * Z K 3 3 + Z K 2 3 ^ 2) +
       Z K 2 2 * (Z K 1 1 * Z K 3 3 + Z K 1 3 ^ 2) +
       Z K 3 3 * (Z K 1 1 * Z K 2 2 + Z K 1 2 ^ 2)) +
      ((Z K 1 1 * Z K 0 2 * Z K 1 3 + Z K 1 1 * Z K 0 3 * Z K 1 2 + Z K 0 1 * Z K 1 2 * Z K 1 3 +
        Z K 1 2 * Z K 1 3 * Z K 2 3 - Z K 1 1 * Z K 2 2 * Z K 3 3) +
       (Z K 1 1 * Z K 0 2 * Z K 1 3 + Z K 1 1 * Z K 0 3 * Z K 1 2 + Z K 0 1 * Z K 1 2 * Z K 1 3 +
        Z K 1 2 * Z K 1 3 * Z K 2 3 - Z K 1 1 * Z K 2 2 * Z K 3 3)) := by ring
  rw [h, add_self_alg K, add_zero]

private theorem d_quartic :
    (group K).polyD.d
      (pPoly K 0 1 * Z K 2 3 + Z K 0 0 * (Z K 1 2 * Z K 1 3) + Z K 1 1 * (Z K 0 2 * Z K 0 3) +
       Z K 0 1 * (Z K 0 2 * Z K 1 3 + Z K 0 3 * Z K 1 2)) =
      pPoly K 0 1 * pPoly K 2 3 + pPoly K 0 2 * pPoly K 1 3 + pPoly K 0 3 * pPoly K 1 2 := by
  simp only [map_add, Differential.product, d_pPoly, d_Z_diag, d_Z01, d_Z02, d_Z03, d_Z12, d_Z13,
    d_Z23, mul_zero, add_zero]
  simp only [pPoly]
  have h :
      (Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2) *
          (Z K 0 2 * Z K 1 3 + Z K 1 2 * Z K 0 3 + Z K 2 2 * Z K 3 3 + Z K 2 3 ^ 2) +
      Z K 0 0 * (Z K 1 2 * (Z K 0 1 * Z K 1 3 + Z K 1 1 * Z K 0 3 + Z K 1 2 * Z K 3 3 +
          Z K 1 3 * Z K 2 3) +
        Z K 1 3 * (Z K 0 1 * Z K 1 2 + Z K 1 1 * Z K 0 2 + Z K 1 2 * Z K 2 3 +
          Z K 1 3 * Z K 2 2)) +
      Z K 1 1 * (Z K 0 2 * (Z K 0 0 * Z K 1 3 + Z K 0 1 * Z K 0 3 + Z K 0 2 * Z K 3 3 +
          Z K 0 3 * Z K 2 3) +
        Z K 0 3 * (Z K 0 0 * Z K 1 2 + Z K 0 1 * Z K 0 2 + Z K 0 2 * Z K 2 3 +
          Z K 0 3 * Z K 2 2)) +
      (Z K 0 1 * ((Z K 0 2 * (Z K 0 1 * Z K 1 3 + Z K 1 1 * Z K 0 3 + Z K 1 2 * Z K 3 3 +
          Z K 1 3 * Z K 2 3) +
        Z K 1 3 * (Z K 0 0 * Z K 1 2 + Z K 0 1 * Z K 0 2 + Z K 0 2 * Z K 2 3 +
          Z K 0 3 * Z K 2 2)) +
        (Z K 0 3 * (Z K 0 1 * Z K 1 2 + Z K 1 1 * Z K 0 2 + Z K 1 2 * Z K 2 3 +
          Z K 1 3 * Z K 2 2) +
        Z K 1 2 * (Z K 0 0 * Z K 1 3 + Z K 0 1 * Z K 0 3 + Z K 0 2 * Z K 3 3 +
          Z K 0 3 * Z K 2 3))) +
        (Z K 0 2 * Z K 1 3 + Z K 0 3 * Z K 1 2) *
          (Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2 + Z K 0 2 * Z K 1 3 + Z K 0 3 * Z K 1 2)) =
      (Z K 0 0 * Z K 1 1 + Z K 0 1 ^ 2) * (Z K 2 2 * Z K 3 3 + Z K 2 3 ^ 2) +
       (Z K 0 0 * Z K 2 2 + Z K 0 2 ^ 2) * (Z K 1 1 * Z K 3 3 + Z K 1 3 ^ 2) +
       (Z K 0 0 * Z K 3 3 + Z K 0 3 ^ 2) * (Z K 1 1 * Z K 2 2 + Z K 1 2 ^ 2) +
      (2 : (group K).Q) *
        (2 * (Z K 0 0 * Z K 0 1 * Z K 1 2 * Z K 1 3) +
         2 * (Z K 0 0 * Z K 0 2 * Z K 1 1 * Z K 1 3) +
         2 * (Z K 0 0 * Z K 0 3 * Z K 1 1 * Z K 1 2) -
         Z K 0 0 * Z K 1 1 * Z K 2 2 * Z K 3 3 +
         Z K 0 0 * Z K 1 2 * Z K 1 3 * Z K 2 3 +
         2 * (Z K 0 1 * Z K 0 1 * Z K 0 2 * Z K 1 3) +
         2 * (Z K 0 1 * Z K 0 1 * Z K 0 3 * Z K 1 2) +
         2 * (Z K 0 1 * Z K 0 2 * Z K 0 3 * Z K 1 1) +
         Z K 0 1 * Z K 0 2 * Z K 1 2 * Z K 3 3 +
         Z K 0 1 * Z K 0 2 * Z K 1 3 * Z K 2 3 +
         Z K 0 1 * Z K 0 3 * Z K 1 2 * Z K 2 3 +
         Z K 0 1 * Z K 0 3 * Z K 1 3 * Z K 2 2 +
         Z K 0 2 * Z K 0 3 * Z K 1 1 * Z K 2 3 +
         Z K 0 2 * Z K 0 3 * Z K 1 2 * Z K 1 3) := by ring
  rw [h, two_eq_zero_alg K, zero_mul, add_zero]

theorem cubic_rel_012 :
    vCls K 0 * pCls K 1 2 + vCls K 1 * pCls K 0 2 + vCls K 2 * pCls K 0 1 = 0 := by
  change (group K).polyD.cls
    (vCycle K 0 * pCycle K 1 2 + vCycle K 1 * pCycle K 0 2 + vCycle K 2 * pCycle K 0 1) = 0
  exact (group K).polyD.cls_eq_zero_iff.mpr ⟨_, d_cubic_012 K⟩

theorem cubic_rel_013 :
    vCls K 0 * pCls K 1 3 + vCls K 1 * pCls K 0 3 + vCls K 3 * pCls K 0 1 = 0 := by
  change (group K).polyD.cls
    (vCycle K 0 * pCycle K 1 3 + vCycle K 1 * pCycle K 0 3 + vCycle K 3 * pCycle K 0 1) = 0
  exact (group K).polyD.cls_eq_zero_iff.mpr ⟨_, d_cubic_013 K⟩

theorem cubic_rel_023 :
    vCls K 0 * pCls K 2 3 + vCls K 2 * pCls K 0 3 + vCls K 3 * pCls K 0 2 = 0 := by
  change (group K).polyD.cls
    (vCycle K 0 * pCycle K 2 3 + vCycle K 2 * pCycle K 0 3 + vCycle K 3 * pCycle K 0 2) = 0
  exact (group K).polyD.cls_eq_zero_iff.mpr ⟨_, d_cubic_023 K⟩

theorem cubic_rel_123 :
    vCls K 1 * pCls K 2 3 + vCls K 2 * pCls K 1 3 + vCls K 3 * pCls K 1 2 = 0 := by
  change (group K).polyD.cls
    (vCycle K 1 * pCycle K 2 3 + vCycle K 2 * pCycle K 1 3 + vCycle K 3 * pCycle K 1 2) = 0
  exact (group K).polyD.cls_eq_zero_iff.mpr ⟨_, d_cubic_123 K⟩

theorem quartic_rel :
    pCls K 0 1 * pCls K 2 3 + pCls K 0 2 * pCls K 1 3 + pCls K 0 3 * pCls K 1 2 = 0 := by
  change (group K).polyD.cls
    (pCycle K 0 1 * pCycle K 2 3 + pCycle K 0 2 * pCycle K 1 3 + pCycle K 0 3 * pCycle K 1 2) = 0
  exact (group K).polyD.cls_eq_zero_iff.mpr ⟨_, d_quartic K⟩

/-- Generators in `(group K).H` and `(group K).FirstExt`. -/
def vH (i : Fin 4) : (group K).H := (group K).comparison.symm (vCls K i)
def pH (i j : Fin 4) : (group K).H := (group K).comparison.symm (pCls K i j)
def vExt (i : Fin 4) : (group K).FirstExt := (group K).barExt (vH K i)
def pExt (i j : Fin 4) : (group K).FirstExt := (group K).barExt (pH K i j)

theorem Z_hom (i j : Fin 4) : (Z K i j).IsHomogeneous 1 :=
  (group K).model.linear_hom ((group K).jetCovector (entry K i (swap j)))

theorem vCls_mem_piece (i : Fin 4) :
    vCls K i ∈ (group K).polyD.piece (homogeneousSubmodule (group K).Index K 1) :=
  ⟨vCycle K i, (mem_homogeneousSubmodule _ _).mpr (Z_hom K i i), rfl⟩

theorem pCls_mem_piece (i j : Fin 4) :
    pCls K i j ∈ (group K).polyD.piece (homogeneousSubmodule (group K).Index K 2) := by
  refine ⟨pCycle K i j, (mem_homogeneousSubmodule _ _).mpr ?_, rfl⟩
  have h1 : (Z K i i * Z K j j).IsHomogeneous 2 :=
    (Z_hom K i i).mul (Z_hom K j j)
  have h2 : (Z K i j ^ 2).IsHomogeneous 2 := by
    rw [pow_two]; exact (Z_hom K i j).mul (Z_hom K i j)
  exact h1.add h2

theorem vH_mem_Hq (i : Fin 4) : vH K i ∈ (group K).Hq 1 := by
  rw [← (group K).comparison_mem_iff, vH, AlgEquiv.apply_symm_apply]
  exact vCls_mem_piece K i

theorem pH_mem_Hq (i j : Fin 4) : pH K i j ∈ (group K).Hq 2 := by
  rw [← (group K).comparison_mem_iff, pH, AlgEquiv.apply_symm_apply]
  exact pCls_mem_piece K i j

theorem vExt_mem_FirstExtq (i : Fin 4) : vExt K i ∈ (group K).FirstExtq 1 := by
  rw [← (group K).barExt_degree]
  exact ⟨vH K i, vH_mem_Hq K i, rfl⟩

theorem pExt_mem_FirstExtq (i j : Fin 4) : pExt K i j ∈ (group K).FirstExtq 2 := by
  rw [← (group K).barExt_degree]
  exact ⟨pH K i j, pH_mem_Hq K i j, rfl⟩

end
end CharTwo.Sp4
