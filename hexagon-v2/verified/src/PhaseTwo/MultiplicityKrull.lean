import PhaseTwo.MultiplicitySeries
import PhaseTwo.MultiplicityOrder
import PhaseTwo.MultiplicityPolynomialLength

/-!
# The local Hilbert–Samuel formula with Krull dimension

At a rational point on any affine scheme of finite type over a field,
the eventual length polynomial has degree the Krull dimension of
the local ring. Its normalized leading coefficient is the number
computed from the iterated forward differences. No equidimensionality,
reducedness, or infinitude of the field is assumed.
-/
namespace PhaseTwo.Multiplicity
open CharTwo Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {m I J : Ideal R} {d n : ℕ} {a b : R}

open Polynomial IsLocalRing

def localLength (m : Ideal R) [m.IsPrime] (q : ℕ) : ℕ∞ :=
  Module.length (Localization.AtPrime m)
    (Localization.AtPrime m ⧸ (maximalIdeal (Localization.AtPrime m))^q)

def IsLengthPolynomial (m : Ideal R) [m.IsPrime] (p : ℚ[X]) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) = ((localLength m n).toNat : ℚ)

variable [hm : m.IsMaximal]

theorem localLength_eq (m : Ideal R) [m.IsMaximal] (q : ℕ) :
    localLength m q = Module.length R (R ⧸ m^q) := by
  let S := Localization.AtPrime m
  let J := (maximalIdeal S)^q
  let e := IsLocalization.AtPrime.equivQuotMaximalIdealPow m S q
  have h : Function.Surjective (algebraMap R (S ⧸ J)) := by
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x,rfl⟩
  have hs : Function.Surjective (algebraMap S (S ⧸ J)) := Ideal.Quotient.mk_surjective
  change Module.length S (S ⧸ J) = _
  exact (Module.length_eq_of_surjective (M := S ⧸ J) hs).trans
    ((Module.length_eq_of_surjective h).symm.trans e.toLinearEquiv.length_eq.symm)

variable [Algebra.FiniteType K R]

theorem Rational.localLength_finite (h : Rational K m) (q : ℕ) : localLength m q ≠ ⊤ := by
  rw [localLength_eq,h.length]
  exact ENat.natCast_ne_top _

theorem HasMultiplicity.krull (h : Rational K m) {e : ℕ} (he : HasMultiplicity K m d e) :
    ringKrullDim (Localization.AtPrime m) = ↑d :=
  le_antisymm (he.dimension_le h) (he.le_dimension h)

theorem Rational.local_polynomial (h : Rational K m) : ∃! p : ℚ[X], IsLengthPolynomial m p := by
  simpa only [IsLengthPolynomial,localLength_eq] using h.length_polynomial

theorem Rational.hilbert_samuel (h : Rational K m) {p : ℚ[X]} (hp : IsLengthPolynomial m p) :
    ringKrullDim (Localization.AtPrime m) = ↑p.natDegree ∧
      0 < multiplicity K m ∧
      (p.natDegree.factorial : ℚ) * p.leadingCoeff = (multiplicity K m : ℚ) := by
  simp only [IsLengthPolynomial,localLength_eq] at hp
  obtain ⟨he,hmul⟩ := h.polynomial_formula hm.ne_top hp
  exact ⟨he.krull h,he.1,hmul⟩

end
end PhaseTwo.Multiplicity
