import PhaseTwo.EtaleNeighborhoodCorrection

/-! # A single principal open and closed part of a scheme of equations -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

variable {D : Type} [CommRing D] [Algebra R D]

theorem iso_component (q : D →ₐ[R] S) (hq : Function.Surjective q)
    (t : D) (ht : q t = 1) (h : ∀ x, q x = 0 → t*x = 0) :
    IsIdempotentElem t ∧ Nonempty (Localization.Away t ≃ₐ[R] S) := by
  have he := h (t-1) (by rw [map_sub,ht,map_one,sub_self])
  rw [mul_sub,mul_one,sub_eq_zero] at he
  refine ⟨he,?_⟩
  let A := Localization.Away t
  let j := algebraMap D A
  have hu : IsUnit (q t) := ht ▸ isUnit_one
  let l : A →ₐ[R] S := IsLocalization.Away.liftAlgHom t hu
  have hj (a : D) : l (j a) = q a :=
    IsLocalization.Away.lift_eq t (g := q.toRingHom) hu a
  have hu' : IsUnit (j t) := IsLocalization.Away.algebraMap_isUnit t
  have hl : Function.Injective l := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj t x
    change x * j t ^ n = j a at ha
    have hz : q a = 0 := by rw [← hj,← ha,map_mul,hx,zero_mul]
    have hz' : j a = 0 := by
      apply hu'.mul_left_cancel
      rw [mul_zero,← map_mul,h a hz,map_zero]
    apply (hu'.pow n).mul_right_cancel
    rw [ha,hz',zero_mul]
  have hs : Function.Surjective l := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨j x,hj x⟩
  exact ⟨AlgEquiv.ofBijective l ⟨hl,hs⟩⟩

open MvPolynomial
variable {n : ℕ}

abbrev equations (Q : Fin n → MvPolynomial (Fin n) R) :=
  MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range (equation Q))

/-- The scheme of an algebra admitting a section of every square-zero
thickening is a principal open-and-closed part of the displayed scheme,
once its variables admit the given square expressions. -/
theorem cut_out [CharP R 2] [IsNoetherianRing R] (h : Splits R S)
    (p : MvPolynomial (Fin n) R →ₐ[R] S) (hp : Function.Surjective p)
    {Q : Fin n → MvPolynomial (Fin n) R} (hq : ∀ i, p (equation Q i) = 0) :
    ∃ t : equations Q, IsIdempotentElem t ∧ Nonempty (Localization.Away t ≃ₐ[R] S) := by
  let J := Ideal.span (Set.range (equation Q))
  have hj : J ≤ RingHom.ker p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hq i
  let q := Ideal.Quotient.liftₐ J p (fun _ ha => hj ha)
  let z := Ideal.Quotient.mkₐ R J
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨a,rfl⟩ := hp y
    exact ⟨z a,rfl⟩
  obtain ⟨t,ht,hcut⟩ := cut_equations h p hp hq
  refine ⟨z t,iso_component q hs _ ht ?_⟩
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective R J x
  change z t * z a = 0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcut a hx)


end
end PhaseTwo.EtaleNeighborhood
