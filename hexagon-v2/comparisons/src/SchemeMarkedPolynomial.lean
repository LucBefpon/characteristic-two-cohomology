import SchemeMarkedGraded
import PhaseTwo.ManuscriptEarlyLocalOrderCoeff

/-!
# Polynomial variables in the tangent ring of a product

The map sends the named variables to their linear classes and coefficients
by the actual projection to the residual ring. Coefficient extraction is
checked directly on filtered monomials, including the case of zero variables.
-/
namespace SchemeMarked
noncomputable section
open CharTwo.Symbol PhaseTwo.Multiplicity PhaseTwo.Manuscript.Local
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable (x : R →ₐ[K] K) (n : ℕ)
local notation "Poly" => MvPolynomial (Fin n) R
local notation "Dg" => (Fin n →₀ ℕ)
local notation "m" => RingHom.ker x
local notation "M" => RingHom.ker (origin x n)

theorem pointed_constant :
    (origin x n).comp (IsScalarTower.toAlgHom K R (Poly)) = x :=
  AlgHom.ext (origin_C x n)

def symbolX (i : Fin n) : Tangent M :=
  term (adic M) 1 (X i) (by rw [adic, pow_one]; exact RingHom.mem_ker.mpr (origin_X x i))

def extendSymbols : MvPolynomial (Fin n) (Tangent m) →ₐ[K] Tangent M where
  __ := eval₂Hom (gradedArrow (pointed_constant x n)).toRingHom (symbolX x n)
  commutes' c := by
    change eval₂Hom _ _ (C (algebraMap K (Tangent m) c)) = _
    rw [eval₂Hom_C]
    exact (gradedArrow (pointed_constant x n)).commutes c

theorem extendSymbols_C (b : Tangent m) :
    extendSymbols x n (C b) = gradedArrow (pointed_constant x n) b :=
  eval₂Hom_C _ _ _

theorem extendSymbols_X (i : Fin n) : extendSymbols x n (X i) = symbolX x n i :=
  eval₂Hom_X' _ _ _

private theorem power_X (i : Fin n) (k : ℕ) :
    ∃ h : (X i : Poly)^k ∈ adic M k,
      (symbolX x n i)^k = term (adic M) k ((X i)^k) h := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨mem_zero _ _, (term_one _ _).symm⟩
  | succ k ih =>
    obtain ⟨h, e⟩ := ih
    rw [pow_succ, pow_succ, e, symbolX, term_mul]
    exact ⟨_, rfl⟩

theorem extendSymbols_monomial (d : Dg) {q : ℕ} {a : R} (ha : a ∈ adic m q) :
    ∃ h : monomial d a ∈ adic M (q + d.degree),
      extendSymbols x n (monomial d (term (adic m) q a ha)) =
        term (adic M) (q + d.degree) (monomial d a) h := by
  induction d using Finsupp.induction₂ with
  | zero =>
    rw [map_zero, add_zero, ← C_apply, ← C_apply, extendSymbols_C, gradedArrow_term]
    exact ⟨_, rfl⟩
  | add_single i k b _ _ ih =>
    obtain ⟨hb, eb⟩ := ih
    obtain ⟨hk, ek⟩ := power_X x n i k
    rw [map_add, Finsupp.degree_single, ← add_assoc, monomial_add_single, monomial_add_single,
      map_mul, map_pow, extendSymbols_X, eb, ek, term_mul]
    exact ⟨_, rfl⟩

def extractPiece (d : Dg) : OnPieces (adic M) (Tangent m) where
  val q p hp := if d.degree ≤ q then
    term (adic m) (q - d.degree) (p.coeff d) (Formal.order_coeff hp d) else 0
  add q a b ha hb := by
    split
    · rw [term_add]
      exact term_congr _ (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply])
    · rw [zero_add]
  kill q a ha h := by
    split
    · rw [term_eq_zero_iff]
      have ht := Formal.order_coeff h d
      change a.coeff d ∈ m ^ (q - d.degree + 1)
      rwa [show q - d.degree + 1 = q + 1 - d.degree by omega]
    · rfl

theorem extractPiece_term (d : Dg) {q : ℕ} {p : Poly} (hp : p ∈ adic M q) :
    (extractPiece x n d).lift (term (adic M) q p hp) =
      if d.degree ≤ q then
        term (adic m) (q - d.degree) (p.coeff d) (Formal.order_coeff hp d) else 0 :=
  OnPieces.lift_term _ _ _ _

theorem extractPiece_monomial (d e : Dg) (z : Tangent m) :
    (extractPiece x n d).lift (extendSymbols x n (monomial e z)) =
      (monomial e z).coeff d := by
  induction z using gr_induction _ with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | hom q a ha =>
    obtain ⟨h, he⟩ := extendSymbols_monomial x n e ha
    rw [he, extractPiece_term, coeff_monomial d e (term (adic m) q a ha)]
    by_cases hde : e = d
    · subst e
      rw [ite_eq_left rfl, ite_eq_left (Nat.le_add_left _ _)]
      have eq : ∀ j (hj : (monomial d a).coeff d ∈ adic m j), j = q →
          term (adic m) j ((monomial d a).coeff d) hj = term (adic m) q a ha := by
        rintro j hj rfl
        exact term_congr _ (by rw [coeff_monomial, ite_eq_left rfl])
      exact eq _ _ (Nat.add_sub_cancel _ _)
    · rw [ite_eq_right hde]
      split
      · rw [term_eq_zero_iff, coeff_monomial, ite_eq_right hde]
        exact Ideal.zero_mem _
      · rfl

theorem extractPiece_apply (d : Dg) (p : MvPolynomial (Fin n) (Tangent m)) :
    (extractPiece x n d).lift (extendSymbols x n p) = p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial e z => exact extractPiece_monomial x n d e z
  | add a b ha hb => rw [map_add, map_add, ha, hb, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem extendSymbols_injective : Function.Injective (extendSymbols x n) := by
  intro p r h
  apply MvPolynomial.ext
  intro d
  rw [← extractPiece_apply x n d p, ← extractPiece_apply x n d r, h]

end
end SchemeMarked

#print axioms SchemeMarked.extendSymbols_C
#print axioms SchemeMarked.extendSymbols_X
#print axioms SchemeMarked.extendSymbols_monomial
#print axioms SchemeMarked.extractPiece_term
#print axioms SchemeMarked.extractPiece_apply
#print axioms SchemeMarked.extendSymbols_injective
