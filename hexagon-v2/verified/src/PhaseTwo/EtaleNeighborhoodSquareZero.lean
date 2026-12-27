import PhaseTwo.EtaleNeighborhoodCover

/-! # The square-zero ideal criterion for formal étaleness -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Etale
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]


/-- The right hand side of the usual square-zero criterion, quantified
over relative algebras. -/
def SquareZero (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ ⦃D : Type⦄ [CommRing D] [Algebra R D] (I : Ideal D), I ^ 2 = ⊥ →
    Function.Bijective ((Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] D) → S →ₐ[R] D ⧸ I)

theorem SquareZero.surjection {D E : Type} [CommRing D] [CommRing E] [Algebra R D] [Algebra R E]
    (h : SquareZero R S) (p : D →ₐ[R] E) (hp : Function.Surjective p)
    (hq : (RingHom.ker p)^2 = ⊥) :
    Function.Bijective (p.comp : (S →ₐ[R] D) → S →ₐ[R] E) := by
  let z := Ideal.Quotient.mkₐ R (RingHom.ker p)
  have hk : RingHom.ker p.toRingHom ≤ RingHom.ker z.toRingHom :=
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let g := p.liftOfSurjective hp z hk
  have hg (x : D) : g (p x) = z x := AlgHom.liftOfSurjective_apply p hp z hk x
  have hi : Function.Injective g := by
    intro a b hab
    obtain ⟨x,rfl⟩ := hp a
    obtain ⟨y,rfl⟩ := hp b
    rw [hg,hg] at hab
    have he : p (x-y) = 0 := Ideal.Quotient.eq.mp hab
    rwa [map_sub,sub_eq_zero] at he
  constructor
  · intro a b hab
    apply (h _ hq).injective
    exact AlgHom.ext fun s => ((hg (a s)).symm.trans
      (congrArg g (DFunLike.congr_fun hab s))).trans (hg (b s))
  intro u
  obtain ⟨v,hv⟩ := (h _ hq).surjective (g.comp u)
  exact ⟨v,AlgHom.ext fun s => hi ((hg (v s)).trans (DFunLike.congr_fun hv s))⟩


end
end PhaseTwo.EtaleNeighborhood
