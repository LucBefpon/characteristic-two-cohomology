import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.CharP.Two

/-!
# A dimension criterion for leading terms of cycles

The two maps out of R model passage from cycle symbols to an early page A
and to the actual associated graded ring C. The first implication on kernels
is provided by lifting early boundaries. No equality of kernels is assumed.
-/
namespace Frontier.Lift
set_option autoImplicit false

def dimensionStatement : Prop :=
  ∀ (A C : Type) [CommRing A] [CommRing C] [IsDomain A]
    (f : A →+* C) (d : ℕ),
    (∀ x : C, ∃ (y : A) (n : ℕ), 0 < n ∧ f y = x ^ n) →
    ringKrullDim A < ↑(d+1) → (↑d ≤ ringKrullDim C) → Function.Injective f

def comparisonStatement : Prop :=
  ∀ (R A C : Type) [CommRing R] [CommRing A] [CommRing C]
    [IsDomain A] [CharP A 2] (u : R →+* A) (v : R →+* C) (d : ℕ),
    Function.Surjective v →
    (∀ r, u r = 0 → v r = 0) →
    (∀ x : A, ∃ r : R, u r = x ^ 2) →
    ringKrullDim A < ↑(d+1) → (↑d ≤ ringKrullDim C) →
    (∀ r, u r = 0 ↔ v r = 0) ∧
    (∃ s : C →+* A, Function.Injective s ∧
       (∀ r, s (v r) = u r) ∧ (∀ a, ∃ c, s c = a ^ 2)) ∧
    IsDomain C

end Frontier.Lift
