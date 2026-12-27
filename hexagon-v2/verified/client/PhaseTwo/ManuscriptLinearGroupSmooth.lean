import PhaseTwo.ManuscriptLinearGroupCoordinates

/-! # Infinitesimal lifting for GLₙ -/
namespace PhaseTwo.ManuscriptLinearGroup
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Chart MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

variable (K : Type) [Field K] (n : ℕ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem lift_det (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hz : ∀ x y, p x = 0 → p y = 0 → x * y = 0) {x : R} (h : IsUnit (p x)) :
    IsUnit x := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨y,hy⟩ := hp (u⁻¹).val
  let z := x*y - 1
  have h₀ : p z = 0 := by unfold z; rw [map_sub,map_mul,map_one,← hu,hy,Units.mul_inv,sub_self]
  have h₁ : x * ((1-z)*y) = 1 := by
    calc
      x * ((1-z)*y) = 1 - z*z := by unfold z; ring
      _ = 1 := by rw [hz z z h₀ h₀,sub_zero]
  exact ⟨⟨x,(1-z)*y,h₁,(mul_comm _ _).trans h₁⟩,rfl⟩

theorem smooth : (group K n).Smooth := by
  apply (coordinates K n).smooth_iff.mp
  intro R S _ _ _ _ p hp hz u
  change Mat n S at u
  choose f hf using fun i j => hp (u.val i j)
  let m := Matrix.of f
  have he : m.map p.toRingHom = u.val := Matrix.ext hf
  have h : IsUnit (p m.det) := by
    change IsUnit (p.toRingHom m.det)
    rw [RingHom.map_det]
    change IsUnit (m.map p.toRingHom).det
    rw [he]
    exact (Matrix.GeneralLinearGroup.det u).isUnit
  exact ⟨Matrix.nonsingInvUnit m (lift_det K p hp hz h),Units.ext he⟩

end
end PhaseTwo.ManuscriptLinearGroup
