import CharTwo.ExampleSp4Tangent

/-!
# Polynomial coordinates `P₁₀` on the Lie algebra of `Sp₄`

The ten upper-triangular entries `Z_{ij}` (`0 ≤ i ≤ j ≤ 3`) of the symmetric
matrix `Z = z J` freely generate `(group K).Q`, giving a canonical isomorphism
`cotangent : P10 K ≃ₐ[K] (group K).Q` and identifying `R`-points of `Lie(Sp₄)`
with symplectic matrices `Mᵀ J + J M = 0` (equivalently symmetric matrices `Z`).
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup MvPolynomial Symbol

variable (K : Type) [Field K] [CharP K 2]

/-- Index set of the 10 upper-triangular entries of a symmetric `4 × 4` matrix. -/
abbrev SymIdx := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}

/-- Ordered pair in `SymIdx` associated to `(i, j)`. -/
def symIdx (i j : Fin 4) : SymIdx :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

theorem symIdx_comm (i j : Fin 4) : symIdx i j = symIdx j i := by
  unfold symIdx
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [dite_eq_left (le_of_lt hlt), dite_eq_right (not_le_of_gt hlt)]
  · rfl
  · rw [dite_eq_right (not_le_of_gt hgt), dite_eq_left (le_of_lt hgt)]

theorem symIdx_of_le {i j : Fin 4} (h : i ≤ j) : symIdx i j = ⟨(i, j), h⟩ :=
  dite_eq_left h

abbrev P10 := MvPolynomial SymIdx K

def readMatrix {R : Type} [CommRing R] [Algebra K R]
    (p : (group K).Q →ₐ[K] R) :
    {M : Matrix (Fin 4) (Fin 4) R // M.transpose * J R + J R * M = 0} :=
  ⟨Matrix.of fun i j => p (zJet K i j), (sympLie_iff_mul_J_symm _).mpr (by
    ext i j
    rw [Matrix.transpose_apply, mul_J_apply_alg K, mul_J_apply_alg K]
    change p (Z K j i) = p (Z K i j)
    rw [Z_symm K j i])⟩

def tangent (R : Type) [CommRing R] [Algebra K R] :
    ((group K).Q →ₐ[K] R) ≃
      {M : Matrix (Fin 4) (Fin 4) R // M.transpose * J R + J R * M = 0} where
  toFun := readMatrix K
  invFun M := atMatrix K M.val M.prop
  left_inv _ := jet_ext K fun i j _ => atMatrix_zJet K _ _ i (swap j)
  right_inv M := Subtype.ext (Matrix.ext fun i j => atMatrix_zJet K M.val M.prop i j)

theorem tangent_entries {R : Type} [CommRing R] [Algebra K R]
    (p : (group K).Q →ₐ[K] R) (i j : Fin 4) :
    (group K).vector p (entry K i j) = (tangent K R p).val i j :=
  (group K).vector_apply p (entry K i j)

def tangentMap : P10 K →ₐ[K] (group K).Q :=
  aeval fun t : SymIdx => Z K t.val.1 t.val.2

theorem tangentMap_X (t : SymIdx) : tangentMap K (X t) = Z K t.val.1 t.val.2 :=
  aeval_X _ t

theorem tangentMap_symIdx (i j : Fin 4) : tangentMap K (X (symIdx i j)) = Z K i j := by
  unfold symIdx
  split_ifs with h
  · exact tangentMap_X K ⟨(i, j), h⟩
  · rw [tangentMap_X, Z_symm]

def genericSymp : Matrix (Fin 4) (Fin 4) (P10 K) :=
  Matrix.of fun i j => X (symIdx i (swap j))

theorem genericSymp_prop :
    (genericSymp K).transpose * J (P10 K) + J (P10 K) * genericSymp K = 0 := by
  rw [sympLie_iff_mul_J_symm]
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply, mul_J_apply_alg K, mul_J_apply_alg K]
  change (X (symIdx j (swap (swap i))) : P10 K) = X (symIdx i (swap (swap j)))
  rw [swap_swap, swap_swap, symIdx_comm]

def cotangentInv : (group K).Q →ₐ[K] P10 K :=
  atMatrix K (genericSymp K) (genericSymp_prop K)

theorem cotangent_left : (cotangentInv K).comp (tangentMap K) = AlgHom.id K (P10 K) := by
  apply MvPolynomial.algHom_ext
  intro t
  rw [AlgHom.comp_apply, AlgHom.id_apply, tangentMap_X, cotangentInv, atMatrix_zJet]
  change X (symIdx t.val.1 (swap (swap t.val.2))) = X t
  rw [swap_swap, symIdx_of_le t.prop]

theorem cotangent_right : (tangentMap K).comp (cotangentInv K) = AlgHom.id K (group K).Q := by
  apply jet_ext K
  intro i j hij
  rw [AlgHom.comp_apply, AlgHom.id_apply, cotangentInv, atMatrix_zJet]
  change tangentMap K (X (symIdx i (swap (swap j)))) = Z K i j
  rw [swap_swap, tangentMap_symIdx]

def cotangent : P10 K ≃ₐ[K] (group K).Q :=
  AlgEquiv.ofAlgHom (tangentMap K) (cotangentInv K) (cotangent_right K) (cotangent_left K)

theorem jet_initial {z : Coord K} (hz : z ∈ (group K).m ^ 1) :
    (group K).initial (reductive K).smooth z hz = (group K).linearJet z :=
  (congrArg ((group K).adicIso (reductive K).smooth)
    ((group K).linearSymbol_mem hz).symm).trans ((group K).adicIso_linearSymbol _ _)

end
end CharTwo.Sp4
