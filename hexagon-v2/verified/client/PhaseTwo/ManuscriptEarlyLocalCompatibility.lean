import PhaseTwo.ManuscriptEarlyLocalExpansion

/-! # Evaluation compatibility on every coefficient of the completed charts -/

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

variable (h : y.comp f = x) (he : w.comp e = z)

/-- Substitution of the squared variables with the completed coefficient map.
The second clause kills every index outside twice the exponent monoid. -/
structure Compatible (h : y.comp f = x) (he : w.comp e = z)
    (α : completion x ≃ₐ[K] MvPowerSeries Ix (completion z))
    (β : completion y ≃ₐ[K] MvPowerSeries Ix (completion w)) : Prop where
  even : ∀ a d, MvPowerSeries.coeff (d+d) (β (pull h a)) =
    pull he (MvPowerSeries.coeff d (α a))
  other : ∀ a d, (∀ c, c+c ≠ d) → MvPowerSeries.coeff d (β (pull h a)) = 0

theorem compatible (hc : ∀ b, v.f (f b) = double Ix R (mapAlgHom e (u.f b))) :
    Compatible h he (chart u) (chart v) := by
  have hp (a : completion x) (t : ℕ) :
      jet y t (f (reprAt a t)) = (pull h a).val t :=
    (jets_apply h t _).symm.trans (congrArg (jets h t) (reprAt_jet _ _))
  constructor
  · intro a d
    apply ext_jet
    intro r
    let t := r+(d+d).degree
    rw [chart_coeff v (hp a t) _ r le_rfl,hc,double_coeff,mapAlgHom_apply,coeff_map,
      pull_project,chart_coeff u (reprAt_jet a t) d r (by dsimp [t]; rw [map_add]; omega)]
    rfl
  intro a d hd
  apply ext_jet
  intro r
  rw [chart_coeff v (hp a (r+d.degree)) _ r le_rfl,hc,double_other d hd,map_zero,map_zero]

end Formal

end
end PhaseTwo.Manuscript.Local
