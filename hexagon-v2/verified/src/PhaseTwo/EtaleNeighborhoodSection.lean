import PhaseTwo.EtaleNeighborhoodSpan

/-! # A section over a first infinitesimal neighbourhood -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Etale
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]


def Splits (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ ⦃D : Type⦄ [CommRing D] [Algebra R D] (p : D →ₐ[R] S),
    Function.Surjective p → (RingHom.ker p)^2 = ⊥ →
    ∃ s : S →ₐ[R] D, p.comp s = AlgHom.id R S

omit [Algebra R S] in
theorem splits_of_lifts {K : Type} [Field K] [Algebra K R] [Algebra K S]
    {f : R →ₐ[K] S} (h : Certificate f) :
    letI := f.toRingHom.toAlgebra; Splits R S := by
  let := f.toRingHom.toAlgebra
  change Splits R S
  intro D _ _ p hp hnil
  let z := Ideal.Quotient.mkₐ R (RingHom.ker p)
  have hk : RingHom.ker p.toRingHom ≤ RingHom.ker z.toRingHom :=
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let g := p.liftOfSurjective hp z hk
  have hh : Function.Bijective (z.comp : (S →ₐ[R] D) → S →ₐ[R] D ⧸ RingHom.ker p) :=
    (Lifts.relative (f := f) h.lifts) _ ⟨2,hnil⟩
  obtain ⟨s,hs⟩ := hh.surjective g
  refine ⟨s,AlgHom.ext fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hp x
  have he : z (s (p y)) = z y :=
    (DFunLike.congr_fun hs (p y)).trans (AlgHom.liftOfSurjective_apply p hp z hk y)
  have hzero : p (s (p y) - y) = 0 := Ideal.Quotient.eq.mp he
  rw [map_sub,sub_eq_zero] at hzero
  exact hzero

variable {P : Type} [CommRing P] [Algebra R P]

theorem first_order_section (h : Splits R S) (p : P →ₐ[R] S)
    (hp : Function.Surjective p) {J : Ideal P} (hj : J ≤ RingHom.ker p)
    (h₂ : (RingHom.ker p)^2 ≤ J) :
    ∃ s : S →ₐ[R] P ⧸ J, ∀ r, ∀ y : P, Ideal.Quotient.mkₐ R J y = s (p r) → p y = p r := by
  let z := Ideal.Quotient.mkₐ R J
  let q := Ideal.Quotient.liftₐ J p (fun _ hx => hj hx)
  have hs : Function.Surjective q := by
    intro x
    obtain ⟨r,rfl⟩ := hp x
    exact ⟨z r,rfl⟩
  have hn : (RingHom.ker q)^2 = ⊥ := by
    rw [pow_two]
    apply bot_unique
    apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective R J a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective R J b
    rw [← map_mul,Ideal.mem_bot]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply h₂
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  obtain ⟨s,he⟩ := h q hs hn
  exact ⟨s,fun r y hy => (congrArg q hy).trans (DFunLike.congr_fun he (p r))⟩


end
end PhaseTwo.EtaleNeighborhood
