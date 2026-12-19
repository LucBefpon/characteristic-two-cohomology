import CharTwo.SymbolCurve
import CharTwo.Reductive

/-!
# Finite jets through the identity

The square-zero lifting property produces arbitrarily long polynomial
jets through the identity with prescribed tangent direction. We only
need existence at each length. No compatibility of arbitrary choices
or algebraization of an infinite formal arc is assumed.
-/

namespace CharTwo.Symbol
open Polynomial
set_option autoImplicit false
noncomputable section

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {G : AffineGroup K A}

namespace Jets

/-- Coefficients up to and excluding degree `n`. -/
abbrev Trunc (B : Type) [CommRing B] (n : ℕ) :=
  B[X] ⧸ Ideal.span {(X : B[X]) ^ n}

abbrev cut (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] (n : ℕ) :
    B[X] →ₐ[K] Trunc B n := Ideal.Quotient.mkₐ K _

theorem cut_surjective (n : ℕ) : Function.Surjective (cut K (B := B) n) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem cut_eq_iff {n : ℕ} {p q : B[X]} :
    cut K n p = cut K n q ↔ X ^ n ∣ p - q :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem cut_zero_iff {n : ℕ} {p : B[X]} : cut K n p = 0 ↔ X ^ n ∣ p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem coeff_eq {n i : ℕ} {p q : B[X]} (he : cut K n p = cut K n q) (hi : i < n) :
    p.coeff i = q.coeff i := by
  have h := X_pow_dvd_iff.mp (cut_eq_iff.mp he) i hi
  rw [coeff_sub] at h
  exact sub_eq_zero.mp h

def truncate (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] (n : ℕ) :
    Trunc B (n+1) →ₐ[K] Trunc B n :=
  Ideal.Quotient.factorₐ K (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow X (Nat.le_succ n)))

theorem truncate_cut (n : ℕ) (p : B[X]) :
    truncate K n (cut K (n+1) p) = cut K n p := rfl

theorem truncate_surjective (n : ℕ) :
    Function.Surjective (truncate K (B := B) n) := by
  intro y
  obtain ⟨p, rfl⟩ := cut_surjective (K := K) n y
  exact ⟨_, truncate_cut n p⟩

theorem truncate_kernel {n : ℕ} (hn : 0 < n)
    (x y : Trunc B (n+1)) (hx : truncate K n x = 0) (hy : truncate K n y = 0) :
    x * y = 0 := by
  obtain ⟨p, rfl⟩ := cut_surjective (K := K) _ x
  obtain ⟨q, rfl⟩ := cut_surjective (K := K) _ y
  rw [truncate_cut, cut_zero_iff] at hx hy
  rw [← map_mul, cut_zero_iff]
  apply dvd_trans (pow_dvd_pow X (show n+1 ≤ n+n by omega))
  rw [pow_add]
  exact mul_dvd_mul hx hy

end Jets

/-- A derivation at the identity with coefficients in a test algebra. -/
structure Direction (G : AffineGroup K A) (B : Type) [CommRing B] [Algebra K B] where
  v : A →ₗ[K] B
  product : ∀ a b, v (a*b) = G.ε a • v b + G.ε b • v a

namespace Direction
open Jets
variable (D : Direction G B)

theorem one : D.v 1 = 0 := by
  have h := D.product 1 1
  rw [one_mul, map_one G.ε, one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem scalar (c : K) : D.v (algebraMap K A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, D.one, smul_zero]

def first (a : A) : B[X] := C (algebraMap K B (G.ε a)) + X * C (D.v a)

theorem first_zero (a : A) : (D.first a).coeff 0 = algebraMap K B (G.ε a) := by
  rw [first, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]

theorem first_one (a : A) : (D.first a).coeff 1 = D.v a := by
  rw [first, coeff_add, coeff_C, ite_eq_right one_ne_zero, zero_add,
    coeff_X_mul _ 0, coeff_C_zero]

theorem first_mul (a b : A) :
    D.first (a*b) - D.first a * D.first b =
      X ^ 2 * (-(C (D.v a) * C (D.v b))) := by
  simp only [first, map_mul, D.product, Algebra.smul_def, map_add]
  ring

def firstJet : A →ₐ[K] Trunc B 2 where
  toFun a := cut K 2 (D.first a)
  map_zero' := by simp [first]
  map_one' := by simp [first, D.one]
  map_add' a b := by
    rw [← map_add]
    apply congrArg (cut K 2)
    simp only [first, map_add, mul_add, add_add_add_comm]
  map_mul' a b := by
    rw [← map_mul, cut_eq_iff, D.first_mul]
    exact dvd_mul_right _ _
  commutes' c := by
    rw [first, D.scalar, AlgHom.commutes, Algebra.algebraMap_self_apply, map_zero,
      mul_zero, add_zero, ← Polynomial.algebraMap_apply, AlgHom.commutes]

/-- A length-n jet with the given linear term. -/
def IsJet {n : ℕ} (J : A →ₐ[K] Trunc B n) : Prop :=
  ∀ a p, J a = cut K n p → cut K 2 p = cut K 2 (D.first a)

theorem jets (smooth : G.Smooth) (n : ℕ) (hn : 2 ≤ n) :
    ∃ J : A →ₐ[K] Trunc B n, D.IsJet J := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨D.firstJet, fun _ _ he => he.symm⟩
  | succ n hn ih =>
    obtain ⟨J, hJ⟩ := ih
    obtain ⟨J', hJ'⟩ := smooth (truncate K n) (truncate_surjective n)
      (truncate_kernel (by omega : 0 < n)) J
    refine ⟨J', fun a p hp => hJ a p ?_⟩
    rw [← hJ', AlgHom.comp_apply, hp, truncate_cut]

end Direction
end
end CharTwo.Symbol
