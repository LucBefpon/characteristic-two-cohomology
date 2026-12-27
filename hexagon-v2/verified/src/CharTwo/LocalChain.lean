import CharTwo.LocalGoingDown

/-!
# Prime chains ending at a point

We pass freely between chains in a localization and chains in the
original ring bounded above by the given prime. Going down lifts
chains below its contraction with the last point still bounded.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false

variable {R A : Type} [CommRing R] [CommRing A]

theorem at_dim_le (P : Ideal A) [P.IsPrime] :
    ringKrullDim (Localization.AtPrime P) ≤ ringKrullDim A := by
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso (Localization.AtPrime P) P
  apply Order.krullDim_le_of_strictMono (fun x => (e x).val)
  exact fun _ _ h => e.strictMono h

theorem le_at_dim_iff (P : Ideal A) [hP : P.IsPrime] {n : ℕ} :
    ↑n ≤ ringKrullDim (Localization.AtPrime P) ↔
      ∃ p : LTSeries (PrimeSpectrum A), p.length = n ∧ p.last.asIdeal ≤ P := by
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso (Localization.AtPrime P) P
  rw [ringKrullDim, Order.krullDim_eq_of_orderIso e, Order.le_krullDim_iff]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨⟨p.length,fun i => (p i).val,fun i => p.step i⟩, hp, p.last.property⟩
  · rintro ⟨p,hp,hle⟩
    refine ⟨⟨p.length,fun i => ⟨p i,?_⟩,fun i => p.step i⟩,hp⟩
    exact (p.strictMono.monotone (Fin.le_last i)).trans (show p.last ≤ ⟨P,hP⟩ from hle)

theorem chain_down [Algebra R A] [IsDomain R] [IsDomain A] [IsIntegrallyClosed R]
    [Module.IsTorsionFree R A] [Algebra.IsIntegral R A]
    (Q : Ideal A) [hQ : Q.IsPrime] (n : ℕ) (p : Fin (n+1) → PrimeSpectrum R)
    (hp : StrictMono p) (hle : ∀ i, (p i).asIdeal ≤ Ideal.under R Q) :
    ∃ q : LTSeries (PrimeSpectrum A), q.length = n ∧ q.last.asIdeal ≤ Q ∧
      (p 0).asIdeal ≤ Ideal.under R q.head.asIdeal := by
  induction n with
  | zero => exact ⟨RelSeries.singleton _ ⟨Q,hQ⟩, rfl, le_rfl, hle 0⟩
  | succ n ih =>
    obtain ⟨q,hq,hQq,hp'⟩ := ih (p ∘ Fin.succ) (hp.comp Fin.strictMono_succ)
      (fun i => hle i.succ)
    have hlt : p 0 < p (Fin.succ 0) := hp (by simp)
    have hl : (p 0).asIdeal < Ideal.under R q.head.asIdeal :=
      lt_of_lt_of_le (show (p 0).asIdeal < (p (Fin.succ 0)).asIdeal from hlt) hp'
    obtain ⟨P,hP,hleP,he⟩ := going_down _ _ hl.le
    have hltP : (⟨P,hP⟩ : PrimeSpectrum A) < q.head := by
      apply lt_of_le_not_ge hleP
      intro h
      exact hl.not_ge ((Ideal.comap_mono h).trans he.le)
    refine ⟨q.cons _ hltP, ?_, ?_, ?_⟩
    · change 0 + q.length + 1 = _
      rw [zero_add, hq]
    · rw [RelSeries.last_cons]; exact hQq
    · rw [RelSeries.head_cons]; exact he.ge

theorem local_dim_integral [Algebra R A] [IsDomain R] [IsDomain A] [IsIntegrallyClosed R]
    [Module.IsTorsionFree R A] [Algebra.IsIntegral R A] (Q : Ideal A) [Q.IsPrime] :
    ringKrullDim (Localization.AtPrime Q) =
      ringKrullDim (Localization.AtPrime (Ideal.under R Q)) := by
  apply le_antisymm
  · let e := IsLocalization.AtPrime.primeSpectrumOrderIso (Localization.AtPrime Q) Q
    let f := IsLocalization.AtPrime.primeSpectrumOrderIso
      (Localization.AtPrime (Ideal.under R Q)) (Ideal.under R Q)
    let g := fun x => f.symm ⟨PrimeSpectrum.comap (algebraMap R A) (e x).val,
      Ideal.comap_mono (e x).property⟩
    apply Order.krullDim_le_of_strictMono g
    intro x y h
    apply f.symm.strictMono
    exact Ideal.IsIntegral.under_lt_under (R := R)
      (I := (e x).val.asIdeal) (J := (e y).val.asIdeal) (e.strictMono h)
  · unfold ringKrullDim Order.krullDim
    apply iSup_le
    intro p
    obtain ⟨r,hr,hrq⟩ := (le_at_dim_iff (Ideal.under R Q) (n := p.length)).mp
      (Order.le_krullDim_iff.mpr ⟨p,rfl⟩)
    obtain ⟨q,hq,hQq,_⟩ := chain_down Q r.length r.toFun r.strictMono (fun i =>
      (show (r i).asIdeal ≤ r.last.asIdeal from r.strictMono.monotone (Fin.le_last i)).trans hrq)
    exact (le_at_dim_iff Q).mpr ⟨q,hq.trans hr,hQq⟩

end
end CharTwo.Local
