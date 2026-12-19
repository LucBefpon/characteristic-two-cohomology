import Mathlib.RingTheory.Spectrum.Prime.Basic
import CharTwo.SymbolGraded
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The generic primes of a filtered algebra

Adjoin an indeterminate to the nonnegative Rees algebra, and let it act as
the inverse Laurent variable. The kernel after reduction of coefficients
modulo a prime gives a prime missing the indeterminate. This construction
preserves strict inclusions.
-/

namespace CharTwo.Local
noncomputable section
open Symbol Polynomial

variable {R : Type} [CommRing R] (W : ℕ → Ideal R) [Filtration W]

/-- One extra polynomial variable will act as the inverse Rees variable. -/
abbrev Family := Polynomial (rees W)

/-- Map into Laurent polynomials before reducing the coefficients. -/
def laurent : Family W →+* LaurentPolynomial R :=
  eval₂RingHom (toLaurent.comp (rees W).subtype) (LaurentPolynomial.T (-1))

theorem laurent_C (r : rees W) : laurent W (C r) = toLaurent r.val :=
  eval₂_C _ _

theorem laurent_X : laurent W X = LaurentPolynomial.T (-1) :=
  eval₂_X _ _

theorem laurent_mono (n : ℕ) (a : R) (ha : a ∈ W n) :
    laurent W (C (mono W n a ha)) = LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) := by
  rw [laurent_C]
  change toLaurent (monomial n a) = _
  rw [← C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow]

def reduceLaurent (p : Ideal R) : Family W →+* LaurentPolynomial (R ⧸ p) :=
  (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk p)).comp (laurent W)

theorem reduce_mono (p : Ideal R) (n : ℕ) (a : R) (ha : a ∈ W n) :
    reduceLaurent W p (C (mono W n a ha)) =
      LaurentPolynomial.C (Ideal.Quotient.mk p a) * LaurentPolynomial.T (n : ℤ) := by
  rw [reduceLaurent, RingHom.comp_apply, laurent_mono,
    ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
    LaurentPolynomial.single_eq_C_mul_T]

theorem reduce_X (p : Ideal R) : reduceLaurent W p X = LaurentPolynomial.T (-1) := by
  rw [reduceLaurent, RingHom.comp_apply, laurent_X]
  change AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk p)
    (AddMonoidAlgebra.single (-1) 1) = AddMonoidAlgebra.single (-1) 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

/-- The prime over a generic point of the family. -/
def generic (p : PrimeSpectrum R) : PrimeSpectrum (Family W) :=
  ⟨RingHom.ker (reduceLaurent W p.asIdeal), RingHom.ker_isPrime _⟩

theorem X_not_generic (p : PrimeSpectrum R) : X ∉ (generic W p).asIdeal := by
  change reduceLaurent W p.asIdeal X ≠ 0
  rw [reduce_X]
  exact (LaurentPolynomial.isUnit_T _).ne_zero

theorem generic_le {p q : PrimeSpectrum R} (h : p ≤ q) : generic W p ≤ generic W q := by
  intro x hx
  change reduceLaurent W p.asIdeal x = 0 at hx
  change reduceLaurent W q.asIdeal x = 0
  have hf : (Ideal.Quotient.factor (show p.asIdeal ≤ q.asIdeal from h)).comp
      (Ideal.Quotient.mk p.asIdeal) = Ideal.Quotient.mk q.asIdeal := rfl
  change AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk q.asIdeal) (laurent W x) = 0
  rw [← hf, AddMonoidAlgebra.mapRingHom_comp, RingHom.comp_apply]
  exact (congrArg _ hx).trans (map_zero _)

theorem mem_generic_const (p : PrimeSpectrum R) (a : R) :
    C (mono W 0 a (mem_zero W a)) ∈ (generic W p).asIdeal ↔ a ∈ p.asIdeal := by
  change reduceLaurent W p.asIdeal _ = 0 ↔ _
  rw [reduce_mono, Nat.cast_zero, LaurentPolynomial.T_zero, mul_one]
  constructor
  · intro h
    have he := congrArg (fun r : LaurentPolynomial (R ⧸ p.asIdeal) => r.coeff 0) h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [LaurentPolynomial.C_apply, ite_true, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] using he
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

theorem generic_strict : StrictMono (generic W) := by
  intro p q h
  refine lt_of_le_not_ge (generic_le W h.le) ?_
  intro he
  apply h.not_ge
  intro a ha
  exact (mem_generic_const W p a).mp (he ((mem_generic_const W q a).mpr ha))

end
end CharTwo.Local
