import PhaseTwo.ManuscriptEarlyLocalCompatibility

/-! # The compatibility predicate for the two canonical product charts -/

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
    (u : Arrow x (Multiplicity.origin z n)) (v : Arrow y (Multiplicity.origin w n))
local notation "Ix" => Fin n
local notation "Dg" => (Ix →₀ ℕ)

def ChartPair (h : y.comp f = x) (he : w.comp e = z) : Prop :=
  Compatible h he (chart u) (chart v)

theorem chartPair (h : y.comp f = x) (he : w.comp e = z)
    (hc : ∀ b, v.f (f b) = double Ix R (mapAlgHom e (u.f b))) :
    ChartPair u v h he := compatible u v h he hc

end Formal

end
end PhaseTwo.Manuscript.Local
