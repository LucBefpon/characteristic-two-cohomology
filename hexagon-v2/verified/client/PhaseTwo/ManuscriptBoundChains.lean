import PhaseTwo.BranchDimension
import PhaseTwo.ABDimensionTensor

/-! # Corollary 10.3, prime chains through a finite union -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

/-- A shifted dimension bound, allowing the empty spectrum. -/
theorem of_chains {X : Type} [Preorder X] (d m : ℕ)
    (h : ∀ p : LTSeries X, (d : WithBot ℕ∞) + ↑p.length ≤ m) :
    (d : WithBot ℕ∞) + Order.krullDim X ≤ m := by
  rcases isEmpty_or_nonempty X with hem|hne
  · rw [Order.krullDim_eq_bot,WithBot.add_bot]
    exact bot_le
  rw [Order.krullDim_eq_iSup_length,← WithBot.coe_natCast,← WithBot.coe_add,
    ← WithBot.coe_natCast,WithBot.coe_le_coe,ENat.add_iSup]
  exact iSup_le fun p => WithBot.coe_le_coe.mp (by
    rw [WithBot.coe_add,WithBot.coe_natCast,WithBot.coe_natCast,WithBot.coe_natCast]
    exact h p)

abbrev Z (J : Ideal R) := PrimeSpectrum.zeroLocus (R := R) J

theorem quotient_dimension (J : Ideal R) :
    ringKrullDim (R ⧸ J) = Order.krullDim (Z J) :=
  Order.krullDim_eq_of_orderIso J.primeSpectrumQuotientOrderIsoZeroLocus

theorem chain_lower (p : LTSeries (PrimeSpectrum R)) (I : Ideal R)
    (h : I ≤ p.head.asIdeal) : (p.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
  rw [quotient_dimension]
  have hh (i) : I ≤ (p i).asIdeal := h.trans (p.strictMono.monotone (Fin.zero_le i))
  let q : LTSeries (Z I) := ⟨p.length,fun i => ⟨p i,hh i⟩,fun i => p.step i⟩
  exact Order.le_krullDim_iff.mpr ⟨q,rfl⟩

/-- A finite union preserves the common shifted dimension bound. -/
theorem union_dimension {ι : Type} [Finite ι] (J : Ideal R) (I : ι → Ideal R)
    (d m : ℕ) (h : (⨅ i, I i) ≤ J)
    (hd : ∀ i, (d : WithBot ℕ∞) + ringKrullDim (R ⧸ I i) ≤ m) :
    (d : WithBot ℕ∞) + ringKrullDim (R ⧸ J) ≤ m := by
  classical
  let := Fintype.ofFinite ι
  rw [quotient_dimension]
  apply of_chains
  intro p
  have hf : Finset.univ.inf I ≤ p.head.1.asIdeal := by
    rw [Finset.inf_univ_eq_iInf]
    exact h.trans p.head.2
  obtain ⟨i,_,hi⟩ := p.head.1.isPrime.inf_le'.mp hf
  let q : LTSeries (PrimeSpectrum R) := p.map Subtype.val (fun _ _ => id)
  exact (add_le_add_right (chain_lower q _ hi) _).trans (hd i)

end
end PhaseTwo.ManuscriptBound
