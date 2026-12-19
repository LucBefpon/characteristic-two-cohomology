import CharTwo.FamilyExtended
import CharTwo.FamilyCountable
import CharTwo.IndexedLift

/-!
# Polynomial coordinates on a Rees module

For a functional killing W(q), shift the Laurent coefficient by q.
Every coefficient that would have a negative exponent vanishes, so
the result is a polynomial. The coordinates are linear over k[t].
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {W : ℕ → Ideal R} [Filtration W]

namespace Coordinates
variable (c : Coordinates fun n => (W n).restrictScalars K)


def onCoeff (i : ℕ) (j : ℤ) :
    (filtration K W).space j →ₗ[K] Polynomial K :=
  (Polynomial.monomial (j + c.q i).toNat).comp
    ((c.f i).comp ((filtration K W).space j).subtype)

def project (i : ℕ) : Rees K W →ₗ[K] Polynomial K :=
  (filtration K W).toIndexedAlgebra.extend (c.onCoeff i)

theorem project_mon (i : ℕ) (j : ℤ) (x : R) (hx : x ∈ W (-j).toNat) :
    c.project i (mon K W j x hx) = Polynomial.monomial (j+c.q i).toNat (c.f i x) :=
  (filtration K W).toIndexedAlgebra.extend_incl _ _ _

theorem vanishes_early (i : ℕ) {j : ℤ} (hj : j+c.q i < 0) (x : R) (hx : x ∈ W (-j).toNat) :
    c.f i x = 0 :=
  c.vanishes _ _ (Filtration.down (W := W) (by omega : c.q i ≤ (-j).toNat) hx)

theorem project_coeff (i : ℕ) (a : Rees K W) (n : ℕ) :
    (c.project i a).coeff n = c.f i (a.val.coeff ((n : ℤ)-c.q i)) := by
  induction a using Family.induction K W with
  | zero =>
    rw [map_zero,Polynomial.coeff_zero]
    exact (map_zero (c.f i)).symm
  | add x y hx hy =>
    rw [map_add,Polynomial.coeff_add,hx,hy]
    change _ = c.f i ((x.val+y.val).coeff _)
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]
  | term j x hx =>
    rw [project_mon,Polynomial.coeff_monomial,mon_val,AddMonoidAlgebra.coeff_single]
    by_cases he : (n : ℤ)-c.q i = j
    · rw [he,Finsupp.single_eq_same,show (j+(c.q i : ℤ)).toNat = n by omega,Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne he,map_zero]
      by_cases h : j+c.q i < 0
      · rw [c.vanishes_early i h x hx,Finsupp.single_zero,Finsupp.zero_apply]
      exact Finsupp.single_eq_of_ne (by omega : n ≠ (j+(c.q i : ℤ)).toNat)

theorem project_X (i : ℕ) (a : Rees K W) :
    c.project i ((Polynomial.X : Polynomial K) • a) = Polynomial.X * c.project i a := by
  rw [Increasing.polynomial_X]
  apply AddMonoidAlgebra.ext
  ext n
  rw [project_coeff,Increasing.parameter_coeff]
  cases n with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    exact c.vanishes_early i (by omega : (0 : ℤ)-c.q i-1+c.q i < 0) _ (a.prop _)
  | succ n =>
    rw [Polynomial.coeff_X_mul,project_coeff,
      show ((n+1 : ℕ) : ℤ)-c.q i-1 = (n : ℤ)-c.q i by omega]

theorem project_smul (i : ℕ) (p : Polynomial K) (x : Rees K W) :
    c.project i (p • x) = p * c.project i x := by
  induction p using Polynomial.induction_on with
  | C a => rw [Increasing.polynomial_C,map_smul,Polynomial.smul_eq_C_mul]
  | add a b ha hb => rw [add_smul,map_add,ha,hb,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ Polynomial.X,mul_smul,project_X,ih,← mul_assoc]

end Coordinates
end
end CharTwo.Family
