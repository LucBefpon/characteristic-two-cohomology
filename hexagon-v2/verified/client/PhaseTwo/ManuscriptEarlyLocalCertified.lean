import PhaseTwo.ManuscriptEarlyLocalChartPair

/-! # Passing a compatible pair of full algebra maps to completions -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Formal
open PhaseTwo.OrbitFieldGradedLocal

variable {x : A →ₐ[K] K} {y : B →ₐ[K] K} {f : A →ₐ[K] B}
    {S : Type} [CommRing S] [Algebra K S] {z : S →ₐ[K] K} {g : B →ₐ[K] S}

open CharTwo.Local.Pairs MvPolynomial

variable {R : Type} [CommRing R] [Algebra K R] {w : R →ₐ[K] K}
    {e : S →ₐ[K] R} {n : ℕ}

structure Square (h : y.comp f = x) (he : w.comp e = z) (n : ℕ) where
  u : Arrow x (Multiplicity.origin z n)
  v : Arrow y (Multiplicity.origin w n)
  eval : ∀ b, v.f (f b) = double (Fin n) R (mapAlgHom e (u.f b))

variable {h : y.comp f = x} {he : w.comp e = z}

theorem Square.completed (p : Square h he n) : Compatible h he (chart p.u) (chart p.v) :=
  chartPair p.u p.v h he p.eval

end Formal

end
end PhaseTwo.Manuscript.Local
