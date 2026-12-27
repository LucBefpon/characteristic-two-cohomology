import CharTwo.LocalAffineDimension

/-!
# Cutting a branch through a prescribed point

We need an incidence curve through a *given* point, so we keep the upper
bound in the specialization lemma `CharTwo.Local.fiber_chain`. The local
principal height theorem used in that proof costs at most one inclusion
at each step.
-/
namespace PhaseTwo.Parity
open CharTwo CharTwo.Local
noncomputable section
set_option autoImplicit false

variable {A : Type} [CommRing A] [IsNoetherianRing A]

/-- A version of `CharTwo.Local.fiber_chain` with an upper bound. -/
theorem cut_chain (t : A) (M : PrimeSpectrum A) (ht : t ∈ M.asIdeal)
    (n : ℕ) (p : Fin (n+1) → PrimeSpectrum A) (hp : StrictMono p)
    (hM : ∀ i, p i ≤ M) :
    ∃ q : LTSeries (PrimeSpectrum A), p 0 ≤ q.head ∧ q.last ≤ M ∧ t ∈ q.head.asIdeal ∧
      n ≤ q.length + 1 ∧ (t ∈ (p 0).asIdeal → n ≤ q.length) := by
  induction n with
  | zero =>
    exact ⟨RelSeries.singleton _ M,hM 0,le_rfl,ht,Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | succ n ih =>
    by_cases ht₀ : t ∈ (p 0).asIdeal
    · exact ⟨⟨n+1,p,fun _ => hp Fin.castSucc_lt_succ⟩,le_rfl,hM _,ht₀,
        Nat.le_succ _,fun _ => le_rfl⟩
    obtain ⟨q,hle,hq,htq,hlen,hmore⟩ := ih (p ∘ Fin.succ) (hp.comp Fin.strictMono_succ)
      (fun i => hM i.succ)
    have hlt : p 0 < p (Fin.succ 0) := hp (by simp)
    by_cases ht₁ : t ∈ (p (Fin.succ 0)).asIdeal
    · exact ⟨q,hlt.le.trans hle,hq,htq,Nat.succ_le_succ (hmore ht₁),fun h => (ht₀ h).elim⟩
    have hsub : (p 0).asIdeal ⊔ Ideal.span {t} ≤ q.head.asIdeal :=
      sup_le (show p 0 ≤ q.head from hlt.le.trans hle)
        ((Ideal.span_singleton_le_iff_mem _).mpr htq)
    obtain ⟨I,hI,hIq⟩ := Ideal.exists_minimalPrimes_le hsub
    let P : PrimeSpectrum A := ⟨I,hI.1.1⟩
    have he : P < q.head := by
      apply lt_of_le_of_ne hIq
      intro h
      have h' : q.head.asIdeal ∈ ((p 0).asIdeal ⊔ Ideal.span {t}).minimalPrimes := h ▸
        (show P.asIdeal ∈ ((p 0).asIdeal ⊔ Ideal.span {t}).minimalPrimes from hI)
      exact hlt.not_ge (height_one (p := (p 0).asIdeal) (q := (p (Fin.succ 0)).asIdeal)
        hlt.le hle t ht₁ h')
    refine ⟨q.cons P he, ?_⟩
    rw [RelSeries.head_cons,RelSeries.last_cons]
    refine ⟨le_sup_left.trans hI.1.2,hq,
      (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hI.1.2),?_,
      fun h => (ht₀ h).elim⟩
    change n + 1 ≤ 0 + q.length + 1 + 1
    rw [zero_add]
    exact Nat.succ_le_succ hlen

theorem cut_list (M : PrimeSpectrum A) (l : List A) (h : ∀ x ∈ l, x ∈ M.asIdeal)
    (p : LTSeries (PrimeSpectrum A)) (hp : p.last ≤ M) (hl : l.length < p.length) :
    ∃ P : Ideal A, P.IsPrime ∧ P < M.asIdeal ∧ p.head.asIdeal ≤ P ∧ ∀ x ∈ l, x ∈ P := by
  induction l generalizing p with
  | nil =>
    have lt : p.head < p.last := by
      apply p.strictMono
      exact (show (0 : ℕ) < p.length from hl)
    exact ⟨_,p.head.isPrime,lt.trans_le hp,le_rfl,fun _ hx => by simp at hx⟩
  | cons x xs ih =>
    obtain ⟨q,h₀,h₁,hx,hlen,_⟩ := cut_chain x M (h x (by simp)) p.length p.toFun p.strictMono
      (fun i => (p.strictMono.monotone (Fin.le_last i)).trans hp)
    obtain ⟨P,hP,hPM,hq,hs⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) q h₁ (by
      simp only [List.length_cons] at hl
      omega)
    refine ⟨P,hP,hPM,(show p.head.asIdeal ≤ q.head.asIdeal from h₀).trans hq,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hq hx
    · exact hs y hy

open MvPolynomial

theorem polynomial_cut {I F : Type} [Finite I] [Field F] (x : I → F)
    (l : List (MvPolynomial I F)) (h : ∀ y ∈ l, aeval x y = 0) (hl : l.length < Nat.card I) :
    ∃ P : Ideal (MvPolynomial I F), P.IsPrime ∧ P < RingHom.ker (aeval (R := F) x) ∧
      ∀ y ∈ l, y ∈ P := by
  let M : PrimeSpectrum (MvPolynomial I F) := ⟨RingHom.ker (aeval (R := F) x),RingHom.ker_isPrime _⟩
  let p : LTSeries (PrimeSpectrum (MvPolynomial I F)) :=
    ⟨Nat.card I,fun i => flag x i.val,fun i => flag_strict x (Nat.lt_succ_self i.val) i.isLt⟩
  obtain ⟨P,hP,hle,_,hm⟩ := cut_list M l h p (flag_point x _) hl
  exact ⟨P,hP,hle,hm⟩

end
end PhaseTwo.Parity
