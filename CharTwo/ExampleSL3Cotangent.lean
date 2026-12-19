import CharTwo.ExampleSL3Tangent

/-!
# Polynomial coordinates on the Lie algebra of SL₃

The eight entries other than `(2, 2)` freely generate `(group K).Q`, and the
`R`-valued points of the Lie algebra correspond bijectively to traceless
three-by-three matrices over `R`.
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol
variable (K : Type) [Field K] [CharP K 2]

abbrev LieIdx := {p : Fin 3 × Fin 3 // p ≠ (2, 2)}
abbrev P8 := MvPolynomial LieIdx K

def readMatrix {R : Type} [CommRing R] [Algebra K R]
    (p : (group K).Q →ₐ[K] R) : {M : Matrix (Fin 3) (Fin 3) R // M.trace = 0} :=
  ⟨Matrix.of fun i j => p (Z K i j), by
    rw [Matrix.trace, Fin.sum_univ_three]
    change p (Z K 0 0) + p (Z K 1 1) + p (Z K 2 2) = 0
    rw [← map_add, ← map_add, trace_jet, map_zero]⟩

def tangent (R : Type) [CommRing R] [Algebra K R] :
    ((group K).Q →ₐ[K] R) ≃ {M : Matrix (Fin 3) (Fin 3) R // M.trace = 0} where
  toFun := readMatrix K
  invFun M := atMatrix K M.val M.prop
  left_inv _ := jet_ext K fun i j _ => atMatrix_entry K _ _ i j
  right_inv M := Subtype.ext (Matrix.ext fun i j => atMatrix_entry K M.val M.prop i j)

theorem tangent_entries {R : Type} [CommRing R] [Algebra K R]
    (p : (group K).Q →ₐ[K] R) (i j : Fin 3) :
    (group K).vector p (entry K i j) = (tangent K R p).val i j :=
  (group K).vector_apply p (entry K i j)

def tangentMap : P8 K →ₐ[K] (group K).Q :=
  aeval fun t : LieIdx => Z K t.val.1 t.val.2

theorem tangentMap_X (t : LieIdx) : tangentMap K (X t) = Z K t.val.1 t.val.2 :=
  aeval_X _ t

def genericTraceless : Matrix (Fin 3) (Fin 3) (P8 K) :=
  Matrix.of fun i j =>
    if h : (i, j) = (2, 2) then
      X ⟨(0, 0), by decide⟩ + X ⟨(1, 1), by decide⟩
    else X ⟨(i, j), h⟩

theorem genericTraceless_trace : (genericTraceless K).trace = 0 := by
  have h2 : CharP (P8 K) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (P8 K)) 2 (by decide)
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, genericTraceless, Matrix.of_apply, dite_true,
    show ((0 : Fin 3), (0 : Fin 3)) ≠ (2, 2) by decide,
    show ((1 : Fin 3), (1 : Fin 3)) ≠ (2, 2) by decide, dite_false]
  exact CharTwo.add_self_eq_zero _

def cotangentInv : (group K).Q →ₐ[K] P8 K :=
  atMatrix K (genericTraceless K) (genericTraceless_trace K)

theorem cotangent_left : (cotangentInv K).comp (tangentMap K) = AlgHom.id K (P8 K) := by
  apply MvPolynomial.algHom_ext
  intro t
  rw [AlgHom.comp_apply, AlgHom.id_apply, tangentMap_X, cotangentInv, atMatrix_entry]
  change (if h : (t.val.1, t.val.2) = (2, 2) then _ else X ⟨(t.val.1, t.val.2), h⟩) = X t
  rw [dite_eq_right t.prop]

theorem cotangent_right : (tangentMap K).comp (cotangentInv K) = AlgHom.id K (group K).Q := by
  apply jet_ext K
  intro i j hij
  rw [AlgHom.comp_apply, AlgHom.id_apply, cotangentInv, atMatrix_entry]
  change tangentMap K (if h : (i, j) = (2, 2) then _ else X ⟨(i, j), h⟩) = Z K i j
  rw [dite_eq_right hij, tangentMap_X]

def cotangent : P8 K ≃ₐ[K] (group K).Q :=
  AlgEquiv.ofAlgHom (tangentMap K) (cotangentInv K) (cotangent_right K) (cotangent_left K)

theorem jet_initial {z : Coord K} (hz : z ∈ (group K).m ^ 1) :
    (group K).initial (reductive K).smooth z hz = (group K).linearJet z :=
  (congrArg ((group K).adicIso (reductive K).smooth)
    ((group K).linearSymbol_mem hz).symm).trans ((group K).adicIso_linearSymbol _ _)

end
end CharTwo.SL3
