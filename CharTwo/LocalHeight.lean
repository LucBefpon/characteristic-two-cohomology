import CharTwo.LocalArtinian
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# A relative form of the principal ideal theorem

The proof stabilizes symbolic powers modulo a parameter and uses
Nakayama in the local ring and again after localizing at a smaller
prime. It will be applied to the inverse variable of a Rees algebra.
-/

namespace CharTwo.Local
noncomputable section
open IsLocalRing

variable {R : Type} [CommRing R] [IsNoetherianRing R]

section
variable [IsLocalRing R]

/-- A decreasing sequence of ideals stabilizes modulo any ideal
supported at the closed point. -/
theorem stable_mod (J : Ideal R) (hJ : maximalIdeal R ≤ J.radical)
    (L : ℕ → Ideal R) (hL : Antitone L) : ∃ n, L n ≤ L (n+1) ⊔ J := by
  let π := Ideal.Quotient.mk J
  let := artinian_quotient J hJ
  let : IsArtinian (R ⧸ J) (R ⧸ J) := isArtinian_of_tower R inferInstance
  let P : ℕ →o (Ideal (R ⧸ J))ᵒᵈ := {
    toFun n := (L n).map π
    monotone' := fun _ _ h => Ideal.map_mono (hL h) }
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes P
  have he : (L n).map π = (L (n+1)).map π := hn _ (Nat.le_succ _)
  refine ⟨n, ?_⟩
  intro x hx
  have hx' : π x ∈ (L (n+1)).map π := he ▸ Ideal.mem_map_of_mem π hx
  obtain ⟨y, hy, heq⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hx'
  exact Submodule.mem_sup.mpr ⟨y, hy, x - y, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp heq.symm,
    add_sub_cancel ..⟩

theorem local_height_one {p q : Ideal R} [p.IsPrime] [q.IsPrime] (hpq : p ≤ q)
    (t : R) (ht : t ∈ maximalIdeal R) (htq : t ∉ q)
    (hm : maximalIdeal R ≤ (p ⊔ Ideal.span {t}).radical) : q ≤ p := by
  let S := Localization.AtPrime q
  let : IsNoetherianRing S := localized_noetherian q
  let m := maximalIdeal S
  let φ := algebraMap R S
  let P := p.map φ
  let L (n : ℕ) := Ideal.under R (P ⊔ m ^ n)
  have hL : Antitone L :=
    fun _ _ h => Ideal.comap_mono (sup_le_sup_left (Ideal.pow_le_pow_right h) _)
  have hp (n : ℕ) : p ≤ L n := fun _ h => Submodule.mem_sup_left (Ideal.mem_map_of_mem φ h)
  have hcancel (n : ℕ) (z : R) (h : t * z ∈ L n) : z ∈ L n := by
    have hu : IsUnit (φ t) := (IsLocalization.AtPrime.isUnit_to_map_iff S q t).mpr htq
    change φ (t * z) ∈ P ⊔ m ^ n at h
    rw [map_mul, Ideal.unit_mul_mem_iff_mem _ hu] at h
    exact h
  obtain ⟨n, hn⟩ := stable_mod _ hm L hL
  have hl : L n ≤ L (n+1) := by
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (ringJacobson_eq_maximalIdeal _).ge
    intro x hx
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (hn hx)
    obtain ⟨u, hu, v, hv, he'⟩ := Submodule.mem_sup.mp hz
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv
    have huv := (L (n+1)).add_mem hy (hp _ hu)
    have hsum : y + u + t * w = x := by rw [← hw, add_assoc, he', he]
    have hw' : w ∈ L n := hcancel n _ <| by
      have ha := (L n).sub_mem hx (hL (Nat.le_succ n) huv)
      rw [← hsum, add_sub_cancel_left] at ha
      exact ha
    exact Submodule.mem_sup.mpr ⟨_, huv, _, Submodule.smul_mem_smul ht hw', hsum⟩
  have he : P ⊔ m ^ n ≤ P ⊔ m ^ (n+1) := by
    have he' := Ideal.map_mono (f := φ) hl
    dsimp only [L, φ] at he'
    rw [IsLocalization.map_under q.primeCompl S, IsLocalization.map_under q.primeCompl S] at he'
    exact he'
  have hpow : m ^ n ≤ P := by
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (ringJacobson_eq_maximalIdeal _).ge
    rw [Ideal.smul_eq_mul, ← pow_succ']
    exact le_sup_right.trans he
  intro x hx
  have hx' : φ x ∈ m := (IsLocalization.AtPrime.to_map_mem_maximal_iff S q x).mpr hx
  have hxpow : x ^ n ∈ Ideal.under R P := by
    rw [Ideal.mem_under, map_pow]
    exact hpow (Ideal.pow_mem_pow hx' _)
  rw [show Ideal.under R P = p from Ideal.under_map_of_isLocalizationAtPrime q hpq] at hxpow
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance n hxpow

end

/-- A minimal prime over a prime enlarged by one element has no
strictly intermediate prime. -/
theorem height_one {p q M : Ideal R} [p.IsPrime] [q.IsPrime] [M.IsPrime]
    (hpq : p ≤ q) (hqM : q ≤ M) (t : R) (htq : t ∉ q)
    (hM : M ∈ (p ⊔ Ideal.span {t}).minimalPrimes) : q ≤ p := by
  let S := Localization.AtPrime M
  let : IsNoetherianRing S := localized_noetherian M
  let φ := algebraMap R S
  have hpM := hpq.trans hqM
  have prime (I : Ideal R) [I.IsPrime] (h : I ≤ M) : (I.map φ).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl S I inferInstance
      (Set.disjoint_left.mpr fun _ h' h'' => h' (h h''))
  let := prime p hpM
  let := prime q hqM
  have ht : φ t ∈ maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S M t).mpr
      (hM.1.2 (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton t))))
  have htn : φ t ∉ q.map φ := by
    intro h
    have hh : t ∈ Ideal.under R (q.map φ) := h
    apply htq
    rwa [Ideal.under_map_of_isLocalizationAtPrime M hqM] at hh
  have hr := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes S M _ hM
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, IsLocalization.AtPrime.map_eq_maximalIdeal M S] at hr
  have le := local_height_one (Ideal.map_mono (f := φ) hpq) _ ht htn hr.ge
  intro x hx
  have he : x ∈ Ideal.under R (p.map φ) := le (Ideal.mem_map_of_mem φ hx)
  rwa [Ideal.under_map_of_isLocalizationAtPrime M hpM] at he

end
end CharTwo.Local
