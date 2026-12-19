import CharTwo.LocalHeight

/-!
# Specialization of finite prime chains at one parameter

A chain of primes missing a parameter and lying below a common
specialization on the parameter fiber specializes to a chain of the
same length. The key step is the relative principal ideal bound.
-/

namespace CharTwo.Local
noncomputable section
variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]

theorem specialize [IsNoetherianRing S] (t : S) (M : PrimeSpectrum S) (ht : t ∈ M.asIdeal)
    (n : ℕ) (p : Fin (n+1) → PrimeSpectrum S) (hp : StrictMono p)
    (htp : ∀ i, t ∉ (p i).asIdeal) (hM : ∀ i, p i ≤ M) :
    ∃ q : LTSeries (PrimeSpectrum S), q.length = n ∧ p 0 ≤ q.head ∧ t ∈ q.head.asIdeal := by
  induction n with
  | zero => exact ⟨RelSeries.singleton _ M, rfl, hM 0, ht⟩
  | succ n ih =>
    obtain ⟨q, hlen, hle, htq⟩ := ih (p ∘ Fin.succ) (hp.comp Fin.strictMono_succ)
      (fun i => htp i.succ) (fun i => hM i.succ)
    have hlt : p 0 < p (Fin.succ 0) := hp (by simp)
    have hsub : (p 0).asIdeal ⊔ Ideal.span {t} ≤ q.head.asIdeal :=
      sup_le (show p 0 ≤ q.head from hlt.le.trans hle)
        ((Ideal.span_singleton_le_iff_mem _).mpr htq)
    obtain ⟨I, hI, hIq⟩ := Ideal.exists_minimalPrimes_le hsub
    let P : PrimeSpectrum S := ⟨I, hI.1.1⟩
    have he : P < q.head := by
      apply lt_of_le_of_ne hIq
      intro h
      have h' : q.head.asIdeal ∈ ((p 0).asIdeal ⊔ Ideal.span {t}).minimalPrimes := h ▸
        (show P.asIdeal ∈ ((p 0).asIdeal ⊔ Ideal.span {t}).minimalPrimes from hI)
      exact hlt.not_ge (height_one (p := (p 0).asIdeal) (q := (p (Fin.succ 0)).asIdeal)
        hlt.le hle t (htp _) h')
    refine ⟨q.cons P he, ?_, ?_⟩
    · change 0 + q.length + 1 = _
      rw [zero_add, hlen]
    · rw [RelSeries.head_cons]
      exact ⟨le_sup_left.trans hI.1.2,
        (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hI.1.2)⟩

/-- A chain of primes containing the kernel descends through a quotient. -/
theorem descend_chain (π : S →+* B) (hπ : Function.Surjective π)
    (q : LTSeries (PrimeSpectrum S)) (h : RingHom.ker π ≤ q.head.asIdeal) :
    ∃ r : LTSeries (PrimeSpectrum B), r.length = q.length := by
  have hk (i : Fin (q.length + 1)) : RingHom.ker π ≤ (q i).asIdeal :=
    h.trans (show q 0 ≤ q i from q.strictMono.monotone (Fin.zero_le _))
  let P (i : Fin (q.length + 1)) : PrimeSpectrum B :=
    ⟨(q i).asIdeal.map π, Ideal.map_isPrime_of_surjective hπ (hk i)⟩
  have hP (i : Fin (q.length+1)) : Ideal.comap π (P i).asIdeal = (q i).asIdeal := by
    rw [show (P i).asIdeal = _ from rfl, Ideal.comap_map_of_surjective π hπ,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr (hk i)]
  refine ⟨⟨q.length, P, ?_⟩, rfl⟩
  intro i
  have hs : q i.castSucc < q i.succ := q.step i
  change (P i.castSucc).asIdeal < (P i.succ).asIdeal
  refine lt_of_le_not_ge (Ideal.map_mono hs.le) ?_
  intro he
  have hh := Ideal.comap_mono (f := π) he
  rw [hP, hP] at hh
  exact hs.not_ge hh

/-- Prime-chain criterion for the dimension of a specialization. -/
theorem dim_le_of_specialization [IsNoetherianRing S]
    (t : S) (M : PrimeSpectrum S) (ht : t ∈ M.asIdeal)
    (P : PrimeSpectrum R → PrimeSpectrum S) (hP : StrictMono P)
    (htP : ∀ p, t ∉ (P p).asIdeal) (hM : ∀ p, P p ≤ M)
    (π : S →+* B) (hπ : Function.Surjective π)
    (hk : ∀ p, RingHom.ker π ≤ (P p).asIdeal ⊔ Ideal.span {t}) :
    ringKrullDim R ≤ ringKrullDim B := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro p
  obtain ⟨q, hlen, hle, htq⟩ := specialize t M ht p.length (P ∘ p.toFun)
    (hP.comp p.strictMono) (fun i => htP _) (fun i => hM _)
  obtain ⟨r, hr⟩ := descend_chain π hπ q ((hk (p 0)).trans
    (sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr htq)))
  exact le_iSup_of_le r (by rw [hr, hlen])

end
end CharTwo.Local
