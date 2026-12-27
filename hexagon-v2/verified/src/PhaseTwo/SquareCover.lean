import PhaseTwo.RootExtensionUniversal

/-! # Finite root extensions induce homeomorphisms on prime spectra -/
namespace PhaseTwo.SquareCover
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {R B : Type} [CommRing R] [CommRing B]

structure Inverses (i : R →+* B) (g : B →+* R) : Prop where
  over : ∀ x, g (i x) = x^2
  under : ∀ z, i (g z) = z^2

namespace Inverses
variable {i : R →+* B} {g : B →+* R} (h : Inverses i g)
include h

theorem under_spectrum (p : PrimeSpectrum B) :
    PrimeSpectrum.comap g (PrimeSpectrum.comap i p) = p := by
  apply PrimeSpectrum.ext
  ext x
  change i (g x) ∈ p.asIdeal ↔ x ∈ p.asIdeal
  rw [h.under]
  exact p.isPrime.pow_mem_iff_mem 2 (by decide)

theorem symm : Inverses g i := ⟨h.under,h.over⟩

def homeo : PrimeSpectrum B ≃ₜ PrimeSpectrum R where
  toFun := PrimeSpectrum.comap i
  invFun := PrimeSpectrum.comap g
  left_inv := h.under_spectrum
  right_inv := h.symm.under_spectrum
  continuous_toFun := PrimeSpectrum.continuous_comap _
  continuous_invFun := PrimeSpectrum.continuous_comap _

end Inverses

theorem roots (K : Type) [Field K] [CharP K 2] [Algebra K R] (s : Set R) :
    Inverses (RootExtension.inclusion K s).toRingHom (RootExtension.original K s) :=
  ⟨RootExtension.original_inclusion K s,RootExtension.exponent K s⟩

end
end PhaseTwo.SquareCover
