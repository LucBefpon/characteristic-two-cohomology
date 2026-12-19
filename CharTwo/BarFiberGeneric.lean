import CharTwo.BarFiberBasic

/-!
# The generic fiber inverts nonzero parameter polynomials
The residue field at the zero ideal is the actual Mathlib fraction
field object of the polynomial ring. Its base change is localization
at the image of all nonzero parameter polynomials.
-/
namespace CharTwo.Family
noncomputable section
open scoped TensorProduct
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {K R : Type} [Field K] [CommRing R] [Algebra (Polynomial K) R]


def genericSet (K R : Type) [Field K] [CommRing R] [Algebra (Polynomial K) R] :
    Submonoid R := Algebra.algebraMapSubmonoid R (nonZeroDivisors (Polynomial K))

theorem mem_genericSet (x : R) :
    x ∈ genericSet K R ↔ ∃ p : Polynomial K, p ≠ 0 ∧ algebraMap (Polynomial K) R p = x := by
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨p,mem_nonZeroDivisors_iff_ne_zero.mp hp,e⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr hp,e⟩

theorem genericSet_nonzero [IsDomain R] (h : Function.Injective (algebraMap (Polynomial K) R)) :
    genericSet K R ≤ nonZeroDivisors R := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := (mem_genericSet _).mp hx
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun he => hp (h (he.trans (map_zero _).symm)))

variable (P : PrimeSpectrum (Polynomial K)) (hP : P.asIdeal = ⊥)

include hP in
theorem generic_residue : IsFractionRing (Polynomial K) P.asIdeal.ResidueField := by
  cases P with
  | mk I h =>
    change I = ⊥ at hP
    subst I
    exact instIsFractionRingResidueFieldBotIdeal

include hP in
theorem generic_isLocalization :
    letI := Algebra.TensorProduct.rightAlgebra (R := Polynomial K)
      (A := P.asIdeal.ResidueField) (B := R)
    IsLocalization (genericSet K R) (fiberAt R P) := by
  let := generic_residue P hP
  exact IsLocalization.tensorRight (S := R) P.asIdeal.ResidueField
    (nonZeroDivisors (Polynomial K))

def genericFiberEquiv (R : Type) [CommRing R] [Algebra (Polynomial K) R] :
    fiberAt R P ≃+* Localization (genericSet K R) := by
  letI := Algebra.TensorProduct.rightAlgebra (R := Polynomial K)
    (A := P.asIdeal.ResidueField) (B := R)
  letI := generic_isLocalization (R := R) P hP
  exact (IsLocalization.algEquiv (genericSet K R) (fiberAt R P)
    (Localization (genericSet K R))).toRingEquiv

theorem genericFiberEquiv_one (x : R) :
    genericFiberEquiv P hP R ((1 : P.asIdeal.ResidueField) ⊗ₜ[Polynomial K] x) =
      algebraMap R (Localization (genericSet K R)) x := by
  let := Algebra.TensorProduct.rightAlgebra (R := Polynomial K)
    (A := P.asIdeal.ResidueField) (B := R)
  let := generic_isLocalization (R := R) P hP
  exact (IsLocalization.algEquiv (genericSet K R) (fiberAt R P)
    (Localization (genericSet K R))).commutes x

theorem genericFiberEquiv_map (p : Polynomial K) (x : R) :
    genericFiberEquiv P hP R ((algebraMap (Polynomial K) P.asIdeal.ResidueField p) ⊗ₜ[Polynomial K] x) =
      algebraMap R (Localization (genericSet K R)) (algebraMap (Polynomial K) R p * x) := by
  rw [← genericFiberEquiv_one P hP, ← Algebra.smul_def, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

end
end CharTwo.Family
