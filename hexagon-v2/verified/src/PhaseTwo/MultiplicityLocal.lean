import CharTwo.SymbolCount
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Local comparison at rational points

The lifting property tests arbitrary rings augmented to the ground
field with nilpotent augmentation ideal. The common affine chart of
a local equivalence is required to have finite type.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

/-- Unique infinitesimal lifting at a specified rational point. -/
def JetAt (f : R →ₐ[K] B) (x : B →ₐ[K] K) : Prop :=
  ∀ (D : Type) [CommRing D] [Algebra K D] (z : D →ₐ[K] K),
    IsNilpotent (RingHom.ker z) → ∀ a : R →ₐ[K] D, z.comp a = x.comp f →
      ∃! b : B →ₐ[K] D, z.comp b = x ∧ b.comp f = a

/-- Two rational germs admitting a common étale chart. -/
def LocalIso (x : R →ₐ[K] K) (y : B →ₐ[K] K) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C)
    (u : C →ₐ[K] K) (f : R →ₐ[K] C) (g : B →ₐ[K] C),
    u.comp f = x ∧ u.comp g = y ∧ JetAt f u ∧ JetAt g u

/-- The product of the given rational point and the origin of affine space. -/
def origin (x : R →ₐ[K] K) (n : ℕ) : MvPolynomial (Fin n) R →ₐ[K] K :=
  x.comp ((MvPolynomial.aeval (R := R) (0 : Fin n → R)).restrictScalars K)

end
end PhaseTwo.Multiplicity
