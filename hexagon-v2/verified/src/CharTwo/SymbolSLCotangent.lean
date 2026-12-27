import CharTwo.SymbolSLTangent

/-!
# Polynomial coordinates on the Lie algebra

The first three entries, in row-major order, are independent linear
coordinates even in characteristic two, and the fourth equals the first.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol
variable (K : Type) [Field K] [CharP K 2]

def readMatrix {R : Type} [CommRing R] [Algebra K R]
    (p : (group K).Q →ₐ[K] R) : Fin 3 → R := ![p (h K),p (u K),p (v K)]

def tangent (R : Type) [CommRing R] [Algebra K R] :
    ((group K).Q →ₐ[K] R) ≃ (Fin 3 → R) where
  toFun := readMatrix K
  invFun := atMatrix K
  left_inv p := jet_ext K (atMatrix_h _ _) (atMatrix_u _ _) (atMatrix_v _ _)
  right_inv y := by
    funext i
    fin_cases i
    · exact atMatrix_h K y
    · exact atMatrix_u K y
    · exact atMatrix_v K y

theorem tangent_entries {R : Type} [CommRing R] [Algebra K R]
    (p : (group K).Q →ₐ[K] R) (i j : Fin 2) :
    (group K).vector p (entry K i j) = tangentMatrix (tangent K R p) i j := by
  have e : atMatrix K (tangent K R p) = p := (tangent K R).symm_apply_apply p
  exact (congrArg (fun g : (group K).Q →ₐ[K] R => g ((group K).linearJet (entry K i j))) e.symm).trans
    (atMatrix_entry K (tangent K R p) i j)

abbrev P3 := MvPolynomial (Fin 3) K

def tangentMap : P3 K →ₐ[K] (group K).Q := aeval ![h K,u K,v K]

theorem tangentMap_h : tangentMap K (X 0) = h K := aeval_X ![h K,u K,v K] 0
theorem tangentMap_u : tangentMap K (X 1) = u K := aeval_X ![h K,u K,v K] 1
theorem tangentMap_v : tangentMap K (X 2) = v K := aeval_X ![h K,u K,v K] 2

theorem tangent_left : (atMatrix K (X : Fin 3 → P3 K)).comp (tangentMap K) =
    AlgHom.id K (P3 K) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,AlgHom.id_apply]
  fin_cases i
  · exact (congrArg _ (tangentMap_h K)).trans (atMatrix_h _ _)
  · exact (congrArg _ (tangentMap_u K)).trans (atMatrix_u _ _)
  · exact (congrArg _ (tangentMap_v K)).trans (atMatrix_v _ _)

theorem tangent_right : (tangentMap K).comp (atMatrix K (X : Fin 3 → P3 K)) =
    AlgHom.id K (group K).Q := by
  apply jet_ext K
  · rw [AlgHom.comp_apply,atMatrix_h,tangentMap_h,AlgHom.id_apply]
  · rw [AlgHom.comp_apply,atMatrix_u,tangentMap_u,AlgHom.id_apply]
  · rw [AlgHom.comp_apply,atMatrix_v,tangentMap_v,AlgHom.id_apply]

def cotangent : P3 K ≃ₐ[K] (group K).Q :=
  AlgEquiv.ofAlgHom (tangentMap K) (atMatrix K (X : Fin 3 → P3 K))
    (tangent_right K) (tangent_left K)

theorem jet_initial {z : Coord K} (hz : z ∈ (group K).m ^ 1) :
    (group K).initial (reductive K).smooth z hz = (group K).linearJet z := by
  exact (congrArg ((group K).adicIso (reductive K).smooth)
    ((group K).linearSymbol_mem hz).symm).trans ((group K).adicIso_linearSymbol _ _)

theorem h_initial (hz : δ K ∈ (group K).m ^ 1) :
    (group K).initial (reductive K).smooth (δ K) hz = h K := by
  rw [jet_initial,δ,map_sub,linearJet_one,sub_zero]

end
end CharTwo.SL2
