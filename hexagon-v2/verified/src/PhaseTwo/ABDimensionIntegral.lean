import PhaseTwo.ABDegreeTate
import CharTwo.LocalAffineDimension

/-! # Krull dimension for an arbitrary integral embedding -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {R S : Type} [CommRing R] [CommRing S]


theorem lift_chain [Algebra R S] [Algebra.IsIntegral R S]
    (hi : Function.Injective (algebraMap R S)) (n : ℕ)
    (p : Fin (n+1) → PrimeSpectrum R) (hp : StrictMono p) :
    ∃ q : LTSeries (PrimeSpectrum S), q.length = n ∧
      Ideal.under R q.last.asIdeal = (p (Fin.last n)).asIdeal := by
  induction n with
  | zero =>
    have hh : Ideal.under R (⊥ : Ideal S) ≤ (p (Fin.last 0)).asIdeal := by
      intro a ha
      have hz : algebraMap R S a = 0 := ha
      rw [hi (hz.trans (map_zero _).symm)]
      exact Ideal.zero_mem _
    obtain ⟨Q,_,hQ,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ hh
    exact ⟨RelSeries.singleton _ ⟨Q,hQ⟩,rfl,e⟩
  | succ n ih =>
    obtain ⟨q,hq,e⟩ := ih (p ∘ Fin.castSucc) (hp.comp Fin.strictMono_castSucc)
    have hlt : Ideal.under R q.last.asIdeal < (p (Fin.last (n+1))).asIdeal := by
      rw [e]
      exact hp (Fin.castSucc_lt_last _)
    obtain ⟨Q,hQ,hQ',e'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ hlt.le
    have hstrict : q.last < (⟨Q,hQ'⟩ : PrimeSpectrum S) := by
      refine lt_of_le_not_ge hQ (fun h => hlt.not_ge ?_)
      rw [← e']
      exact Ideal.comap_mono h
    refine ⟨q.snoc _ hstrict,?_,?_⟩
    · change q.length + 0 + 1 = _
      rw [hq,add_zero]
    rw [RelSeries.last_snoc]
    exact e'

/-- Equality even without Noetherian or domain hypotheses. -/
theorem integral_dimension [Algebra R S] [Algebra.IsIntegral R S]
    (hi : Function.Injective (algebraMap R S)) : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm integral_dim_le
  apply iSup_le
  intro p
  obtain ⟨q,hq,_⟩ := lift_chain hi p.length p p.strictMono
  exact Order.le_krullDim_iff.mpr ⟨q,hq⟩

theorem finite_dimension (f : R →+* S) (hi : Function.Injective f) (hf : f.Finite) :
    ringKrullDim S = ringKrullDim R := by
  let := f.toAlgebra
  let : Module.Finite R S := hf
  let := Algebra.IsIntegral.of_finite R S
  exact integral_dimension (R := R) (S := S) hi

end
end PhaseTwo.ABDimension
