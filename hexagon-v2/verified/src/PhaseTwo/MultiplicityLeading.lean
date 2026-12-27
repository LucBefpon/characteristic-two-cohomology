import PhaseTwo.MultiplicityDifference

/-!
# Comparison of normalized leading coefficients
-/
namespace PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false

variable {f g : Sequence} {d l : ℕ} {e b : ℤ}

theorem eventual_negative (h : ∃ N, ∀ n ≥ N, diff d f n < 0) :
    ∃ N, ∀ n ≥ N, f n < 0 := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    obtain ⟨N,hN⟩ := h
    have bound (n : ℕ) (hn : n ≥ N) : diff d f n + n ≤ diff d f N + N := by
      induction n,hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn hr =>
        have ht := hN n hn
        simp only [diff] at ht
        omega
    refine ⟨N + (diff d f N).toNat + 1,fun n hn => ?_⟩
    have ht := bound n (by omega)
    omega

theorem Reaches.nonneg (h : Reaches f d e) (hp : ∀ n, 0 ≤ f n) : 0 ≤ e := by
  by_contra! he
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := eventual_negative (d := d) (f := f)
    ⟨N,fun n hn => (hN n hn).trans_lt he⟩
  exact (not_lt_of_ge (hp M)) (hM M le_rfl)

theorem Reaches.compare (h : Reaches f d e) (h' : Reaches g d b) (hle : ∀ n, f n ≤ g n) :
    e ≤ b :=
  sub_nonneg.mp ((h'.sub h).nonneg (fun n => sub_nonneg.mpr (hle n)))

theorem Numerical.bounded (h : Numerical f) (hg : Reaches g d 0)
    (hf : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ g n) : Reaches f d 0 := by
  obtain ⟨n,hn⟩ := h
  suffices ∀ k, Reaches f (d+k) 0 → Reaches f d 0 from
    this n (hn.increase (by omega))
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro hk
    obtain ⟨e,he⟩ := Reaches.previous (d := d+k) hk
    have h₁ := he.nonneg hf
    have h₂ := he.compare (hg.increase (by omega)) hle
    exact ih ((le_antisymm h₂ h₁ : e = 0) ▸ he)

theorem Numerical.positive (h : Numerical f) (hf : ∀ n, 0 ≤ f n)
    (hp : ∀ n, 0 < f (n+1)) : ∃ d e, 0 < e ∧ Reaches f d e := by
  obtain ⟨n,hn⟩ := h
  induction n with
  | zero =>
    obtain ⟨N,hN⟩ := hn
    exact False.elim ((hp N).ne' (hN (N+1) N.le_succ))
  | succ n ih =>
    obtain ⟨e,he⟩ := hn.previous
    rcases (he.nonneg hf).eq_or_lt with hz | hpos
    · exact ih (hz.symm ▸ he)
    exact ⟨n,e,hpos,he⟩

theorem Reaches.unique (h : Reaches f d e) (h' : Reaches f l b)
    (he : 0 < e) (hb : 0 < b) : d = l ∧ e = b := by
  rcases lt_trichotomy d l with hlt | rfl | hgt
  · exact (hb.ne' (h'.constant (h.next.increase hlt))).elim
  · exact ⟨rfl,h.constant h'⟩
  · exact (he.ne' (h.constant (h'.next.increase hgt))).elim

end
end PhaseTwo.Multiplicity
