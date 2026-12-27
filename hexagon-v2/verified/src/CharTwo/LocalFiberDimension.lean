import CharTwo.LocalSpecialization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.AdjoinRoot

/-!
# Dimension and a single parameter

Allow a chain to meet the parameter divisor. Compared to specialization
of a disjoint chain this can cost one strict inclusion, exactly at its
first encounter with the divisor. For a polynomial algebra in one
variable over a Noetherian Jacobson ring, a closed point supplies a
monic equation. The resulting divisor is integral over the base.
-/

namespace CharTwo.Local
noncomputable section
variable {R A : Type} [CommRing R] [CommRing A]

theorem fiber_chain [IsNoetherianRing A] (t : A) (M : PrimeSpectrum A)
    (ht : t ∈ M.asIdeal) (n : ℕ) (p : Fin (n+1) → PrimeSpectrum A) (hp : StrictMono p)
    (hM : ∀ i, p i ≤ M) :
    ∃ q : LTSeries (PrimeSpectrum A), p 0 ≤ q.head ∧ t ∈ q.head.asIdeal ∧
      n ≤ q.length + 1 ∧ (t ∈ (p 0).asIdeal → n ≤ q.length) := by
  induction n with
  | zero => exact ⟨RelSeries.singleton _ M, hM 0, ht, Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | succ n ih =>
    by_cases ht₀ : t ∈ (p 0).asIdeal
    · exact ⟨⟨n+1,p,fun _ => hp Fin.castSucc_lt_succ⟩, le_rfl, ht₀,
        Nat.le_succ _, fun _ => le_rfl⟩
    obtain ⟨q, hle, htq, hlen, hmore⟩ := ih (p ∘ Fin.succ) (hp.comp Fin.strictMono_succ)
      (fun i => hM i.succ)
    have hlt : p 0 < p (Fin.succ 0) := hp (by simp)
    by_cases ht₁ : t ∈ (p (Fin.succ 0)).asIdeal
    · exact ⟨q, hlt.le.trans hle, htq, Nat.succ_le_succ (hmore ht₁), fun h => (ht₀ h).elim⟩
    have hsub : (p 0).asIdeal ⊔ Ideal.span {t} ≤ q.head.asIdeal :=
      sup_le (show p 0 ≤ q.head from hlt.le.trans hle)
        ((Ideal.span_singleton_le_iff_mem _).mpr htq)
    obtain ⟨I, hI, hIq⟩ := Ideal.exists_minimalPrimes_le hsub
    let P : PrimeSpectrum A := ⟨I, hI.1.1⟩
    have he : P < q.head := by
      apply lt_of_le_of_ne hIq
      intro h
      have h' : q.head.asIdeal ∈ ((p 0).asIdeal ⊔ Ideal.span {t}).minimalPrimes := h ▸
        (show P.asIdeal ∈ ((p 0).asIdeal ⊔ Ideal.span {t}).minimalPrimes from hI)
      exact hlt.not_ge (height_one (p := (p 0).asIdeal) (q := (p (Fin.succ 0)).asIdeal)
        hlt.le hle t ht₁ h')
    refine ⟨q.cons P he, ?_⟩
    rw [RelSeries.head_cons]
    refine ⟨le_sup_left.trans hI.1.2,
      (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hI.1.2), ?_,
      fun h => (ht₀ h).elim⟩
    change n + 1 ≤ 0 + q.length + 1 + 1
    rw [zero_add]
    exact Nat.succ_le_succ hlen

theorem integral_dim_le [Algebra R A] [Algebra.IsIntegral R A] :
    ringKrullDim A ≤ ringKrullDim R := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
  intro p q hpq
  exact Ideal.IsIntegral.under_lt_under (R := R) (I := p.asIdeal) (J := q.asIdeal) hpq

open Polynomial

theorem exists_monic [IsJacobsonRing R] (M : Ideal R[X]) [M.IsMaximal] :
    ∃ f : R[X], f.Monic ∧ f ∈ M := by
  let := Ideal.Quotient.field M
  let := finite_of_finite_type_of_isJacobsonRing R (R[X] ⧸ M)
  obtain ⟨f, hm, he⟩ := IsIntegral.of_finite R ((Ideal.Quotient.mkₐ R M) X)
  change aeval ((Ideal.Quotient.mkₐ R M) X) f = 0 at he
  rw [aeval_algHom_apply, aeval_X_left_apply, Ideal.Quotient.mkₐ_eq_mk] at he
  exact ⟨f, hm, Ideal.Quotient.eq_zero_iff_mem.mp he⟩

theorem poly_dim_lt [IsNoetherianRing R] [IsJacobsonRing R] {d : ℕ}
    (hd : ringKrullDim R < ↑d) : ringKrullDim R[X] < ↑(d+1) := by
  apply Order.krullDim_lt_coe_iff.mpr
  intro p
  obtain ⟨M, hM, hp⟩ := Ideal.exists_le_maximal p.last.asIdeal p.last.isPrime.ne_top
  obtain ⟨f, hm, hf⟩ := exists_monic M
  obtain ⟨q, _, hq, hlen, _⟩ := fiber_chain f ⟨M,hM.isPrime⟩ hf p.length p.toFun p.strictMono
    (fun i => (p.strictMono.monotone (Fin.le_last i)).trans hp)
  obtain ⟨r, hr⟩ := descend_chain (AdjoinRoot.mk f) AdjoinRoot.mk_surjective q
    (fun a ha => (Ideal.span_singleton_le_iff_mem _).mpr hq
      (Ideal.mem_span_singleton.mpr (AdjoinRoot.mk_eq_zero.mp ha)))
  have := AdjoinRoot.isIntegral_of_monic hm
  have hlt : ringKrullDim (AdjoinRoot f) < ↑d := integral_dim_le.trans_lt hd
  have hrl := Order.krullDim_lt_coe_iff.mp hlt r
  rw [hr] at hrl
  exact lt_of_le_of_lt hlen (Nat.succ_lt_succ hrl)

end
end CharTwo.Local
