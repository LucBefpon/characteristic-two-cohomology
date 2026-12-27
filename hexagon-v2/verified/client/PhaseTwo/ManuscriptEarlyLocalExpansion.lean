import PhaseTwo.ManuscriptEarlyLocalTruncation
import CharTwo.LocalDoubling

/-! # Completed product charts and their coefficients -/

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

def chart : completion x ≃ₐ[K] MvPowerSeries Ix (completion z) :=
  (iso u).trans (seriesIso z n)

theorem chart_coeff {a : completion x} {b : A} {t : ℕ} (h : jet x t b = a.val t)
    (d : Dg) (r : ℕ) (k : r + d.degree ≤ t) :
    projectJet z r (MvPowerSeries.coeff d (chart u a)) = jet z r ((u.f b).coeff d) := by
  have he : jet (Multiplicity.origin z n) t (u.f b) = (iso u a).val t :=
    (jets_apply u.point t b).symm.trans (congrArg (jets u.point t) h)
  exact expand_coeff he _ _ k

theorem double_other (d : Dg) (hd : ∀ c, c+c ≠ d) (p : MvPolynomial Ix R) :
    (double Ix R p).coeff d = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial c b => rw [double_monomial,coeff_monomial,ite_eq_right (hd c)]
  | add a b ha hb =>
    rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ha,hb,add_zero]

theorem chart_complete (b : A) (d : Dg) :
    MvPowerSeries.coeff d (chart u (complete x b)) = complete z ((u.f b).coeff d) :=
  expand_complete z (u.f b) d

end Formal

end
end PhaseTwo.Manuscript.Local
