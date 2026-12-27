import PhaseTwo.ManuscriptEarlyLocalOrderCoeff
import Mathlib.RingTheory.MvPowerSeries.Basic

/-! # Reading formal coefficients off compatible finite jets -/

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
open MvPolynomial
variable (x : A →ₐ[K] K) {n : ℕ}
local notation "Ix" => Fin n
local notation "Poly" => MvPolynomial Ix A
local notation "Dg" => (Ix →₀ ℕ)
local notation "Xo" => Multiplicity.origin x n

variable {x}

def reprAt (a : completion x) (r : ℕ) : A := (jet_surj x r (a.val r)).choose

theorem reprAt_jet (a : completion x) (r : ℕ) : jet x r (reprAt a r) = a.val r :=
  (jet_surj x r (a.val r)).choose_spec

theorem restrict_repr {a : completion x} {u : A} {r t : ℕ}
    (h : jet x t u = a.val t) (k : r ≤ t) : jet x r u = a.val r :=
  (congrArg (cut x k) h).trans (a.property k)

theorem coeff_congr (d : Dg) (r : ℕ) {p q : Poly} {t : ℕ}
    (h : jet (Xo) t p = jet (Xo) t q) (k : r + d.degree ≤ t) :
    jet x r (p.coeff d) = jet x r (q.coeff d) := by
  have hc := order_coeff ((jet_eq _ _ _ _).mp h) d
  rw [AddMonoidAlgebra.coeff_sub] at hc
  exact (jet_eq _ _ _ _).mpr (Ideal.pow_le_pow_right
    (show r+1 ≤ t+1 - d.degree by omega) hc)

def coefficient (a : completion (Xo)) (d : Dg) : completion x :=
  ⟨fun r => jet x r ((reprAt a (r+d.degree)).coeff d),by
    intro i j h
    rw [cut_jet]
    exact coeff_congr d i ((restrict_repr (reprAt_jet a (j+d.degree))
      (Nat.add_le_add_right h d.degree)).trans (reprAt_jet a _).symm) le_rfl⟩

def expand (a : completion (Xo)) : MvPowerSeries Ix (completion x) := coefficient a

theorem expand_coeff {a : completion (Xo)} {p : Poly} {t : ℕ}
    (h : jet (Xo) t p = a.val t) (d : Dg) (r : ℕ) (k : r+d.degree ≤ t) :
    projectJet x r (MvPowerSeries.coeff d (expand a)) = jet x r (p.coeff d) :=
  coeff_congr d r ((reprAt_jet a _).trans (restrict_repr h k).symm) le_rfl

theorem ext_jet {a b : completion x} (h : ∀ r, projectJet x r a = projectJet x r b) : a = b :=
  Subtype.ext (funext h)

end Formal

end
end PhaseTwo.Manuscript.Local
