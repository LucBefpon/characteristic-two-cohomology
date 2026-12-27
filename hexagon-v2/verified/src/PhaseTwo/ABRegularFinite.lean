import PhaseTwo.AB

/-! # Finite Frobenius on augmented affine algebras -/

namespace PhaseTwo.ABRegular
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.FamilyFields
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing R]

/-- Iterated Frobenius is integral, including on nonreduced algebras. -/
theorem integral_power [CharP R 2] (e : ℕ) : (iterateFrobenius R 2 e).IsIntegral := by
  intro x
  let : Algebra R R := (iterateFrobenius R 2 e).toAlgebra
  exact IsIntegral.of_pow (n := 2^e) (pow_pos (by decide) e)
    (isIntegral_algebraMap (R := R) (x := x))

theorem finite_power [CharP R 2] (h : (frobenius R 2).Finite) (e : ℕ) :
    (iterateFrobenius R 2 e).Finite := by
  induction e with
  | zero =>
    rw [iterateFrobenius_zero]
    exact RingHom.Finite.of_surjective _ (fun x => ⟨x, rfl⟩)
  | succ e ih =>
    rw [iterateFrobenius_add, iterateFrobenius_one]
    exact ih.comp h

/-- Affine algebras over F-finite fields are F-finite. -/
theorem finite_affine [CharP R 2] [Algebra K R] [Algebra.FiniteType K R]
    (h : (frobenius K 2).Finite) (e : ℕ) : (iterateFrobenius R 2 e).Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨integral_power e, ?_⟩
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K R)
  rw [← RingHom.iterateFrobenius_comm]
  exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp (finite_power h e).finiteType

/-- Conversely, a rational point detects finiteness of Frobenius on the ground field. -/
theorem finite_base [CharP R 2] [Algebra K R] (a : R →ₐ[K] K)
    (h : (frobenius R 2).Finite) : (frobenius K 2).Finite := by
  have ha := RingHom.Finite.of_surjective a.toRingHom
    (fun x => ⟨algebraMap K R x, a.commutes x⟩)
  apply RingHom.Finite.of_comp_finite (f := a.toRingHom)
  rw [← RingHom.frobenius_comm]
  exact ha.comp h

theorem criterion [Algebra K R] [Algebra.FiniteType K R] (a : R →ₐ[K] K)
    (h : SplittingDomain R) : StronglyFRegular R ↔ (frobenius K 2).Finite := by
  let := h.char
  constructor
  · intro t
    apply finite_base a
    rw [← iterateFrobenius_one]
    exact Push.finite_iff.mp (t.finite 1)
  · intro hf
    exact ⟨h.domain, h.char, fun e => Push.finite_iff.mpr (finite_affine hf e), h.splits⟩

theorem finite_perfect [PerfectRing K 2] : (frobenius K 2).Finite :=
  RingHom.Finite.of_surjective _ (surjective_frobenius K 2)

theorem finite_closed [IsAlgClosed K] : (frobenius K 2).Finite :=
  RingHom.Finite.of_surjective _ (fun x => IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2))

end
end PhaseTwo.ABRegular
