import PhaseTwo.ManuscriptBoundChains

/-! # Corollary 10.3, codimension at least two in a polynomial ring -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

theorem below_nonprincipal [IsDomain R] [UniqueFactorizationMonoid R] (P : PrimeSpectrum R)
    (h : ¬ P.asIdeal.IsPrincipal) :
    ∃ Q U : PrimeSpectrum R, Q < U ∧ U < P := by
  have hn : P.asIdeal ≠ ⊥ := fun he => h (he.symm ▸ (inferInstance : (⊥ : Ideal R).IsPrincipal))
  obtain ⟨a,ha,hp⟩ := P.isPrime.exists_mem_prime_of_ne_bot hn
  let U := Ideal.span ({a} : Set R)
  have ht : U < P.asIdeal := by
    apply lt_of_le_of_ne (P.asIdeal.span_singleton_le_iff_mem.mpr ha)
    intro he
    exact h (he ▸ (inferInstance : U.IsPrincipal))
  have hb : (⊥ : Ideal R) < U :=
    bot_lt_iff_ne_bot.mpr (fun he => hp.ne_zero (Ideal.span_singleton_eq_bot.mp he))
  exact ⟨⟨⊥,inferInstance⟩,⟨U,(Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩,hb,ht⟩

/-- Every prime over the ideal has at least two strict predecessors. -/
theorem codim_two_polynomial {ι : Type} [Fintype ι] (J : Ideal (MvPolynomial ι K))
    (h : ∀ P : Ideal (MvPolynomial ι K), P.IsPrime → J ≤ P → ¬ P.IsPrincipal) :
    2 + ringKrullDim (MvPolynomial ι K ⧸ J) ≤ Fintype.card ι := by
  rw [quotient_dimension]
  change ((2 : ℕ) : WithBot ℕ∞) + _ ≤ _
  apply of_chains
  intro p
  let q : LTSeries (PrimeSpectrum (MvPolynomial ι K)) := p.map Subtype.val (fun _ _ => id)
  obtain ⟨Q,U,hq,hu⟩ := below_nonprincipal q.head (h _ q.head.isPrime p.head.2)
  let s := q.cons U hu
  have hs : Q < s.head := by
    rw [show s = _ from rfl,RelSeries.head_cons]
    exact hq
  have hl : (s.cons Q hs).length = 2 + p.length := by
    change 0 + (0 + p.length + 1) + 1 = 2 + p.length
    omega
  rw [← Nat.cast_add,← Nat.card_eq_fintype_card,← ABDimension.polynomial_dimension K ι]
  exact Order.le_krullDim_iff.mpr ⟨s.cons Q hs,hl⟩

end
end PhaseTwo.ManuscriptBound
