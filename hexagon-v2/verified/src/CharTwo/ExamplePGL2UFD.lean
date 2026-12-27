import CharTwo.ExamplePGL2Geom
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# UFD class groups, irreducibility of `X₀² + X₁ X₂`, and principal ideals on `Loc K`

Supports Cotner's Picard / class group calculation (`CharTwo.ExamplePGL2ClassGroup`):
* `conic_irreducible`, `conic_prime`: `X₀² + X₁ X₂` is irreducible (hence prime) in `K[X₀, X₁, X₂]`.
* `loc_unit_even_deg`: every unit of `Loc K = K[X₀, X₁, X₂][1/(X₀² + X₁ X₂)]` is pure homogeneous
  of even degree.
* `ufd_invertible_principal`, `ufd_classGroup_subsingleton`: every invertible ideal of a UFD is
  principal, hence every UFD has trivial `ClassGroup`.
* `loc_invertible_principal`: every invertible ideal of `Loc K` is principal.
-/
namespace CharTwo.PGL2.Cotner
noncomputable section
set_option autoImplicit false
open MvPolynomial

/-! ### Irreducibility of the conic and even degree of units in `Loc K` -/

section ConicPrime
variable (K : Type) [Field K]

private def p3ToPoly2 : P3 K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 3) 2)).trans (MvPolynomial.finSuccEquiv K 2)

private theorem p3ToPoly2_conic :
    p3ToPoly2 K (conic K) =
      Polynomial.C (X (0 : Fin 2)) * Polynomial.X + Polynomial.C (X (1 : Fin 2) ^ 2) := by
  simp only [p3ToPoly2, AlgEquiv.trans_apply, conic, map_add, map_pow, map_mul,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change MvPolynomial.finSuccEquiv K 2 (X (Fin.succ (1 : Fin 2))) ^ 2 +
      MvPolynomial.finSuccEquiv K 2 (X (Fin.succ (0 : Fin 2))) *
        MvPolynomial.finSuccEquiv K 2 (X (0 : Fin 3)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ,
    MvPolynomial.finSuccEquiv_X_succ]
  rw [add_comm, ← map_pow]

/-- In `K[X₀, X₁]`, any common divisor of `X₀` and `X₁²` is a unit. -/
private theorem isUnit_of_dvd_X0_dvd_X1_sq {a : MvPolynomial (Fin 2) K}
    (h0 : a ∣ X (0 : Fin 2)) (h1 : a ∣ X (1 : Fin 2) ^ 2) : IsUnit a := by
  let e := MvPolynomial.finSuccEquiv K 1
  obtain ⟨c₀, hc₀⟩ := h0
  obtain ⟨c₁, hc₁⟩ := h1
  let p := e a
  let q₀ := e c₀
  let q₁ := e c₁
  have hpq₀ : p * q₀ = Polynomial.X := by
    have h := congrArg e hc₀.symm
    rw [map_mul, MvPolynomial.finSuccEquiv_X_zero] at h
    exact h
  have hpq₁ : p * q₁ = Polynomial.C (X (0 : Fin 1) ^ 2) := by
    have h := congrArg e hc₁.symm
    rw [map_mul, map_pow] at h
    have hX1 : e (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
      MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
    rw [hX1, ← map_pow] at h
    exact h
  have hp0 : p ≠ 0 := by
    intro h; rw [h, zero_mul] at hpq₀; exact Polynomial.X_ne_zero hpq₀.symm
  have hq₁0 : q₁ ≠ 0 := by
    intro h; rw [h, mul_zero] at hpq₁
    have hne : (Polynomial.C (X (0 : Fin 1) ^ 2) : Polynomial (MvPolynomial (Fin 1) K)) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero 2 (X_ne_zero 0))
    exact hne hpq₁.symm
  have hdeg0 : p.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hpq₁
    rw [Polynomial.natDegree_mul hp0 hq₁0, Polynomial.natDegree_C] at hd
    omega
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hcoeff1 := congrArg (fun f : Polynomial (MvPolynomial (Fin 1) K) => f.coeff 1) hpq₀
  rw [hpC, Polynomial.coeff_C_mul, Polynomial.coeff_X_one] at hcoeff1
  have hu0 : IsUnit (p.coeff 0) := isUnit_iff_exists_inv.mpr ⟨q₀.coeff 1, hcoeff1⟩
  have hup : IsUnit p := by rw [hpC]; exact hu0.map Polynomial.C
  have ha_eq : e.symm p = a := e.symm_apply_apply a
  rw [← ha_eq]
  exact hup.map e.symm.toRingHom

/-- The conic polynomial `X₀² + X₁ X₂` is irreducible in `K[X₀, X₁, X₂]`. -/
theorem conic_irreducible : Irreducible (conic K) := by
  rw [← MulEquiv.irreducible_iff (p3ToPoly2 K).toMulEquiv]
  change Irreducible (p3ToPoly2 K (conic K))
  rw [p3ToPoly2_conic]
  set P : Polynomial (MvPolynomial (Fin 2) K) :=
    Polynomial.C (X (0 : Fin 2)) * Polynomial.X + Polynomial.C (X (1 : Fin 2) ^ 2)
  have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := X_ne_zero 0
  have hP1 : P.coeff 1 = X (0 : Fin 2) := by
    rw [show P = Polynomial.C (X (0 : Fin 2)) * Polynomial.X + Polynomial.C (X (1 : Fin 2) ^ 2) from rfl,
      Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  have hP0c : P.coeff 0 = X (1 : Fin 2) ^ 2 := by
    rw [show P = Polynomial.C (X (0 : Fin 2)) * Polynomial.X + Polynomial.C (X (1 : Fin 2) ^ 2) from rfl,
      Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  have hPdeg : P.natDegree = 1 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by simp)
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
    · exact Polynomial.le_natDegree_of_ne_zero (hP1.symm ▸ hX0)
  have hP0 : P ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hPdeg; exact one_ne_zero hPdeg.symm
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨Q, hPQ⟩ := hu.exists_right_inv
    have hQ0 : Q ≠ 0 := by intro h; rw [h, mul_zero] at hPQ; exact zero_ne_one hPQ
    have hd := congrArg Polynomial.natDegree hPQ
    rw [Polynomial.natDegree_mul hP0 hQ0, hPdeg, Polynomial.natDegree_one] at hd
    omega
  · intro A B hAB
    have hA0 : A ≠ 0 := by intro h; rw [h, zero_mul] at hAB; exact hP0 hAB
    have hB0 : B ≠ 0 := by intro h; rw [h, mul_zero] at hAB; exact hP0 hAB
    have hd := congrArg Polynomial.natDegree hAB
    rw [hPdeg, Polynomial.natDegree_mul hA0 hB0] at hd
    have hcases : A.natDegree = 0 ∨ B.natDegree = 0 := by omega
    rcases hcases with hAd | hBd
    · left
      have hAC : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hAd
      have h0 : A.coeff 0 ∣ X (0 : Fin 2) := ⟨B.coeff 1, by
        have hc := congrArg (fun f : Polynomial (MvPolynomial (Fin 2) K) => f.coeff 1) hAB
        rw [hP1, hAC, Polynomial.coeff_C_mul] at hc; exact hc⟩
      have h1 : A.coeff 0 ∣ X (1 : Fin 2) ^ 2 := ⟨B.coeff 0, by
        have hc := congrArg (fun f : Polynomial (MvPolynomial (Fin 2) K) => f.coeff 0) hAB
        rw [hP0c, hAC, Polynomial.coeff_C_mul] at hc; exact hc⟩
      rw [hAC]
      exact (isUnit_of_dvd_X0_dvd_X1_sq K h0 h1).map Polynomial.C
    · right
      have hBC : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hBd
      have h0 : B.coeff 0 ∣ X (0 : Fin 2) := ⟨A.coeff 1, by
        have hc := congrArg (fun f : Polynomial (MvPolynomial (Fin 2) K) => f.coeff 1) hAB
        rw [hP1, mul_comm, hBC, Polynomial.coeff_C_mul] at hc; exact hc⟩
      have h1 : B.coeff 0 ∣ X (1 : Fin 2) ^ 2 := ⟨A.coeff 0, by
        have hc := congrArg (fun f : Polynomial (MvPolynomial (Fin 2) K) => f.coeff 0) hAB
        rw [hP0c, mul_comm, hBC, Polynomial.coeff_C_mul] at hc; exact hc⟩
      rw [hBC]
      exact (isUnit_of_dvd_X0_dvd_X1_sq K h0 h1).map Polynomial.C

/-- `conic K = X₀² + X₁ X₂` is a prime element of `K[X₀, X₁, X₂]`. -/
theorem conic_prime : Prime (conic K) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (conic_irreducible K)

private theorem poly_unit_eq_C {R : Type} [CommRing R] [IsDomain R] {f : Polynomial R}
    (hf : IsUnit f) : ∃ r : R, IsUnit r ∧ f = Polynomial.C r := by
  obtain ⟨g, hfg⟩ := hf.exists_right_inv
  have hf0 : f ≠ 0 := by intro h; rw [h, zero_mul] at hfg; exact zero_ne_one hfg
  have hg0 : g ≠ 0 := by intro h; rw [h, mul_zero] at hfg; exact zero_ne_one hfg
  have hd := congrArg Polynomial.natDegree hfg
  rw [Polynomial.natDegree_mul hf0 hg0, Polynomial.natDegree_one] at hd
  have hdeg : f.natDegree = 0 := by omega
  have hC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 := congrArg (fun p : Polynomial R => p.coeff 0) hfg
  rw [hC, Polynomial.coeff_C_mul] at hc0
  simp only [Polynomial.coeff_one, ↓reduceIte] at hc0
  exact ⟨f.coeff 0, isUnit_iff_exists_inv.mpr ⟨g.coeff 0, hc0⟩, hC⟩

private theorem mvpoly_unit_eq_C :
    ∀ {n : ℕ} {F : MvPolynomial (Fin n) K}, IsUnit F → ∃ c : K, F = MvPolynomial.C c
  | 0, F, _ => by
    let e := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
    refine ⟨e F, e.injective ?_⟩
    rw [C_eq_algebraMap, AlgEquiv.commutes]
    rfl
  | n + 1, F, hF => by
    let e := MvPolynomial.finSuccEquiv K n
    obtain ⟨a, ha, hFa⟩ := poly_unit_eq_C (hF.map e.toRingHom)
    obtain ⟨c, rfl⟩ := mvpoly_unit_eq_C ha
    refine ⟨c, e.injective ?_⟩
    change e F = Polynomial.C (MvPolynomial.C c) at hFa
    rw [hFa, C_eq_algebraMap, C_eq_algebraMap, AlgEquiv.commutes, Polynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply]

private theorem p3_unit_hom0 {F : P3 K} (hF : IsUnit F) : F.IsHomogeneous 0 := by
  obtain ⟨c, rfl⟩ := mvpoly_unit_eq_C K hF
  exact isHomogeneous_C (Fin 3) c

private theorem dvd_prime_pow_associated {R : Type} [CommRing R] [IsDomain R] {p : R}
    (hp : Prime p) : ∀ {k : ℕ} {F G : R}, F * G = p ^ k → ∃ a ≤ k, Associated (p ^ a) F
  | 0, F, G, h => by
    rw [pow_zero] at h
    exact ⟨0, le_rfl, by
      rw [pow_zero]
      exact (associated_one_iff_isUnit.mpr (isUnit_iff_exists_inv.mpr ⟨G, h⟩)).symm⟩
  | k + 1, F, G, h => by
    have hdvd : p ∣ F * G := ⟨p ^ k, by rw [h, pow_succ']⟩
    rcases hp.dvd_or_dvd hdvd with ⟨F', rfl⟩ | ⟨G', rfl⟩
    · have h' : F' * G = p ^ k := mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, h, pow_succ'])
      obtain ⟨a, ha, u, hu⟩ := dvd_prime_pow_associated hp h'
      refine ⟨a + 1, Nat.succ_le_succ ha, u, ?_⟩
      calc
        p ^ (a + 1) * (u : R) = p * (p ^ a * (u : R)) := by rw [pow_succ', mul_assoc]
        _ = p * F' := by rw [hu]
    · have h' : F * G' = p ^ k := mul_left_cancel₀ hp.ne_zero (by
        calc p * (F * G') = F * (p * G') := by ring
          _ = p ^ (k + 1) := h
          _ = p * p ^ k := pow_succ' p k)
      obtain ⟨a, ha, hass⟩ := dvd_prime_pow_associated hp h'
      exact ⟨a, Nat.le_succ_of_le ha, hass⟩

/-- Every unit of `Loc K = K[X₀, X₁, X₂][1/(X₀² + X₁ X₂)]` is pure homogeneous of even degree. -/
theorem loc_unit_even_deg (u : (Loc K)ˣ) :
    ∃ k : ℤ, ∀ d ≠ 2 * k, degPart K d u.val = 0 := by
  obtain ⟨F, m, hF⟩ := exists_mul_qInv K u.val
  obtain ⟨G, n, hG⟩ := exists_mul_qInv K (u⁻¹ : (Loc K)ˣ).val
  have h1 : (ι K F * qInv K ^ m) * (ι K G * qInv K ^ n) = 1 := by
    rw [← hF, ← hG, Units.mul_inv]
  have hmul_conic : ι K (F * G) = ι K (conic K ^ (m + n)) := by
    have hq : ι K (conic K) ^ (m + n) * qInv K ^ (m + n) = 1 := by
      rw [← mul_pow, conic_mul_qInv, one_pow]
    calc
      ι K (F * G) = (ι K F * ι K G) * (qInv K ^ (m + n) * ι K (conic K) ^ (m + n)) := by
        rw [map_mul, mul_comm (qInv K ^ _), hq, mul_one]
      _ = ((ι K F * qInv K ^ m) * (ι K G * qInv K ^ n)) * ι K (conic K) ^ (m + n) := by
        rw [pow_add]; ring
      _ = ι K (conic K ^ (m + n)) := by rw [h1, one_mul, map_pow]
  have hinj : Function.Injective (ι K) :=
    IsLocalization.injective (Loc K) (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero (conic_ne_zero K)))
  have hFG : F * G = conic K ^ (m + n) := hinj hmul_conic
  obtain ⟨a, _, v, hv⟩ := dvd_prime_pow_associated (conic_prime K) hFG
  have hv_hom : v.val.IsHomogeneous 0 := p3_unit_hom0 K v.isUnit
  have hF_hom : F.IsHomogeneous (2 * a) := by
    rw [← hv]
    have hc : (conic K ^ a).IsHomogeneous (2 * a) := by
      simpa [mul_comm] using (conic_isHomogeneous K).pow a
    simpa using hc.mul hv_hom
  refine ⟨(a : ℤ) - (m : ℤ), fun d hd => ?_⟩
  rw [hF, degPart_hom_mul_qInv K hF_hom m d, ite_eq_right (by omega)]

end ConicPrime

/-! ### Invertible ideals in UFDs and `Loc K` are principal -/

section UFDClassGroup

private theorem exists_finset_mul_sum {R : Type} [CommRing R] {I J : Ideal R} {x : R}
    (hx : x ∈ I * J) :
    ∃ (n : ℕ) (a b : Fin n → R), (∀ i, a i ∈ I) ∧ (∀ i, b i ∈ J) ∧ x = ∑ i, a i * b i := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro m hm k hk
    exact ⟨1, fun _ => m, fun _ => k, fun _ => hm, fun _ => hk, by simp⟩
  · rintro _ _ ⟨n₁, a₁, b₁, ha₁, hb₁, rfl⟩ ⟨n₂, a₂, b₂, ha₂, hb₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_, ?_, ?_⟩
    · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using ha₁ j
      · simpa using ha₂ j
    · intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using hb₁ j
      · simpa using hb₂ j
    · rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by simp

/-- In any unique factorization domain, every invertible ideal is principal. -/
theorem ufd_invertible_principal {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {I J : Ideal R} {c : R} (hc : c ≠ 0)
    (hIJ : I * J = Ideal.span {c}) : I.IsPrincipal := by
  classical
  have : NormalizationMonoid R :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
  have : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  have hc_mem : c ∈ I * J := hIJ ▸ Ideal.mem_span_singleton_self c
  obtain ⟨n, a, b, ha, hb, hsum⟩ := exists_finset_mul_sum hc_mem
  let g : R := Finset.univ.gcd a
  let h : R := Finset.univ.gcd b
  have hga (i : Fin n) : g ∣ a i := Finset.gcd_dvd (Finset.mem_univ i)
  have hhb (i : Fin n) : h ∣ b i := Finset.gcd_dvd (Finset.mem_univ i)
  choose a' ha' using hga
  choose b' hb' using hhb
  have hgh_dvd : g * h ∣ c := by
    refine ⟨∑ i, a' i * b' i, ?_⟩
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha' i, hb' i]; ring
  obtain ⟨d, hd⟩ := hgh_dvd
  have hg0 : g ≠ 0 := by intro hz; rw [hz, zero_mul, zero_mul] at hd; exact hc hd
  have hh0 : h ≠ 0 := by intro hz; rw [hz, mul_zero, zero_mul] at hd; exact hc hd
  have hd0 : d ≠ 0 := by intro hz; rw [hz, mul_zero] at hd; exact hc hd
  have hd_unit : IsUnit d := by
    by_contra hnu
    obtain ⟨f, hf_prime, hf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors d hd0
    have hf_ne : f ≠ 0 := by
      intro hf0; rw [hf0, Multiset.prod_zero] at hf_assoc
      exact hnu (associated_one_iff_isUnit.mp hf_assoc.symm)
    obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hf_ne
    have hp : Prime p := hf_prime p hp_mem
    have hpd : p ∣ d := dvd_trans (Multiset.dvd_prod hp_mem) hf_assoc.dvd
    have hexA : ∃ i, ¬ p ∣ a' i := by
      by_contra hall; push Not at hall
      have hgp : g * p ∣ g := Finset.dvd_gcd fun i _ => by
        obtain ⟨k, hk⟩ := hall i; exact ⟨k, by rw [ha' i, hk]; ring⟩
      obtain ⟨k, hk⟩ := hgp
      have h1 : p * k = 1 := mul_left_cancel₀ hg0 (by rw [← mul_assoc, ← hk, mul_one])
      exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨k, h1⟩)
    have hexB : ∃ j, ¬ p ∣ b' j := by
      by_contra hall; push Not at hall
      have hhp : h * p ∣ h := Finset.dvd_gcd fun j _ => by
        obtain ⟨k, hk⟩ := hall j; exact ⟨k, by rw [hb' j, hk]; ring⟩
      obtain ⟨k, hk⟩ := hhp
      have h1 : p * k = 1 := mul_left_cancel₀ hh0 (by rw [← mul_assoc, ← hk, mul_one])
      exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨k, h1⟩)
    obtain ⟨i, hi⟩ := hexA
    obtain ⟨j, hj⟩ := hexB
    have hmem : a i * b j ∈ Ideal.span {c} := hIJ ▸ Ideal.mul_mem_mul (ha i) (hb j)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hmul_eq : (g * h) * (a' i * b' j) = (g * h) * (d * q) := by
      calc (g * h) * (a' i * b' j) = (g * a' i) * (h * b' j) := by ring
        _ = a i * b j := by rw [← ha' i, ← hb' j]
        _ = c * q := hq
        _ = (g * h) * (d * q) := by rw [hd]; ring
    have hd_dvd : d ∣ a' i * b' j := ⟨q, mul_left_cancel₀ (mul_ne_zero hg0 hh0) hmul_eq⟩
    rcases hp.dvd_or_dvd (dvd_trans hpd hd_dvd) with h1 | h2
    · exact hi h1
    · exact hj h2
  obtain ⟨u, hu⟩ := hd_unit
  have hg_mem : g ∈ I := by
    have hgd : g * d = ∑ i, b' i * a i := by
      apply mul_left_cancel₀ hh0
      calc
        h * (g * d) = g * h * d := by ring
        _ = c := hd.symm
        _ = ∑ i, a i * b i := hsum
        _ = ∑ i, a i * (h * b' i) := Finset.sum_congr rfl fun i _ => by rw [hb' i]
        _ = h * ∑ i, b' i * a i := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hmem_gd : g * d ∈ I := by
      rw [hgd]
      exact I.sum_mem fun i _ => I.mul_mem_left (b' i) (ha i)
    have hmul_u : (u⁻¹ : Rˣ).val * (g * d) = g := by
      rw [← hu, mul_left_comm, Units.inv_mul, mul_one]
    rw [← hmul_u]
    exact I.mul_mem_left _ hmem_gd
  have hsum_ab : ∑ i, a' i * b' i = d := by
    apply mul_left_cancel₀ (mul_ne_zero hg0 hh0)
    calc
      (g * h) * ∑ i, a' i * b' i = ∑ i, (g * a' i) * (h * b' i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, a i * b i := Finset.sum_congr rfl fun i _ => by rw [← ha' i, ← hb' i]
      _ = c := hsum.symm
      _ = (g * h) * d := hd
  refine ⟨⟨g, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hg_mem)⟩⟩
  intro x hx
  rw [Ideal.mem_span_singleton]
  have hxg (j : Fin n) : g ∣ x * b' j := by
    have hmem : x * b j ∈ Ideal.span {c} := hIJ ▸ Ideal.mul_mem_mul hx (hb j)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    refine ⟨d * q, mul_left_cancel₀ hh0 ?_⟩
    calc
      h * (x * b' j) = x * (h * b' j) := by ring
      _ = x * b j := by rw [← hb' j]
      _ = c * q := hq
      _ = h * (g * (d * q)) := by rw [hd]; ring
  have hxd : g ∣ x * d := by
    rw [← hsum_ab, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [show x * (a' i * b' i) = a' i * (x * b' i) by ring]
      exact dvd_mul_of_dvd_right (hxg i) (a' i)
  obtain ⟨q, hq⟩ := hxd
  refine ⟨(u⁻¹ : Rˣ).val * q, ?_⟩
  calc
    x = (u⁻¹ : Rˣ).val * (x * d) := by rw [← hu, mul_left_comm, Units.inv_mul, mul_one]
    _ = (u⁻¹ : Rˣ).val * (g * q) := by rw [hq]
    _ = g * ((u⁻¹ : Rˣ).val * q) := by ring

/-- Clearing denominators of an invertible fractional ideal gives an invertible integral ideal. -/
theorem fractional_clear_denom {R : Type} [CommRing R] [IsDomain R]
    (I : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ) :
    ∃ (c : R), c ≠ 0 ∧ I.val.num * (I⁻¹ : (FractionalIdeal _ _)ˣ).val.num = Ideal.span {c} := by
  let S := nonZeroDivisors R
  let K := FractionRing R
  have h1 := FractionalIdeal.den_mul_self_eq_num' S K I.val
  have h2 := FractionalIdeal.den_mul_self_eq_num' S K (I⁻¹ : (FractionalIdeal S K)ˣ).val
  let c : R := (I.val.den : R) * ((I⁻¹ : (FractionalIdeal S K)ˣ).val.den : R)
  have hc : c ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero I.val.den.2)
    (nonZeroDivisors.ne_zero (I⁻¹ : (FractionalIdeal S K)ˣ).val.den.2)
  refine ⟨c, hc, FractionalIdeal.coeIdeal_injective (K := K) ?_⟩
  dsimp only
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton, ← h1, ← h2]
  have hmul_ss : FractionalIdeal.spanSingleton S (algebraMap R K I.val.den) *
      FractionalIdeal.spanSingleton S (algebraMap R K (I⁻¹ : _).val.den) =
      FractionalIdeal.spanSingleton S (algebraMap R K c) := by
    rw [← map_mul, ← map_mul]
  calc
    (FractionalIdeal.spanSingleton S (algebraMap R K I.val.den) * I.val) *
        (FractionalIdeal.spanSingleton S (algebraMap R K (I⁻¹ : _).val.den) * (I⁻¹ : _).val)
        = (FractionalIdeal.spanSingleton S (algebraMap R K I.val.den) *
            FractionalIdeal.spanSingleton S (algebraMap R K (I⁻¹ : _).val.den)) *
          (I.val * (I⁻¹ : _).val) := by ring
    _ = FractionalIdeal.spanSingleton S (algebraMap R K c) * 1 := by
        rw [hmul_ss, Units.mul_inv]
    _ = FractionalIdeal.spanSingleton S (algebraMap R K c) := mul_one _

/-- If `I : Ideal R` has principal fractional ideal `↑I` in `FractionRing R`, then `I` is principal. -/
theorem ideal_isPrincipal_of_coe_isPrincipal {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
    (h : ((I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) :
      Submodule R (FractionRing R)).IsPrincipal) : I.IsPrincipal := by
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff _).mp h
  have hx_mem : x ∈ (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) := by
    rw [hx]; exact FractionalIdeal.mem_spanSingleton_self _ x
  obtain ⟨a, _, rfl⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).mp hx_mem
  have heq : I = Ideal.span {a} := FractionalIdeal.coeIdeal_injective (K := FractionRing R) (by
    dsimp only
    rw [FractionalIdeal.coeIdeal_span_singleton]; exact hx)
  exact ⟨⟨a, heq⟩⟩

/-- Every UFD has trivial class group. -/
theorem ufd_classGroup_subsingleton {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] : Subsingleton (ClassGroup R) := by
  refine subsingleton_iff.mpr fun x y => ?_
  have hall : ∀ z : ClassGroup R, z = 1 := by
    refine ClassGroup.induction (FractionRing R) fun I => ?_
    rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff]
    obtain ⟨c, hc, hmul⟩ := fractional_clear_denom I
    obtain ⟨⟨g, hg⟩⟩ := ufd_invertible_principal hc hmul
    have hden := FractionalIdeal.den_mul_self_eq_num' (nonZeroDivisors R) (FractionRing R) I.val
    rw [hg, FractionalIdeal.coeIdeal_span_singleton] at hden
    have hd_ne : (algebraMap R (FractionRing R) (I.val.den : R)) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero I.val.den.2
        ((IsFractionRing.injective R (FractionRing R)) (h0.trans (map_zero _).symm))
    refine ⟨(algebraMap R (FractionRing R) (I.val.den : R))⁻¹ * algebraMap R (FractionRing R) g, ?_⟩
    have hinv : FractionalIdeal.spanSingleton (nonZeroDivisors R)
        (algebraMap R (FractionRing R) (I.val.den : R))⁻¹ *
        FractionalIdeal.spanSingleton (nonZeroDivisors R)
        (algebraMap R (FractionRing R) (I.val.den : R)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hd_ne, map_one]
    calc
      I.val = 1 * I.val := (one_mul _).symm
      _ = FractionalIdeal.spanSingleton (nonZeroDivisors R)
            (algebraMap R (FractionRing R) (I.val.den : R))⁻¹ *
          (FractionalIdeal.spanSingleton (nonZeroDivisors R)
            (algebraMap R (FractionRing R) (I.val.den : R)) * I.val) := by
        rw [← mul_assoc, hinv]
      _ = FractionalIdeal.spanSingleton (nonZeroDivisors R)
            ((algebraMap R (FractionRing R) (I.val.den : R))⁻¹ * algebraMap R (FractionRing R) g) := by
        rw [hden, ← map_mul]
  rw [hall x, hall y]

private theorem map_comap_loc (K : Type) [Field K] (I : Ideal (Loc K)) :
    Ideal.map (ι K).toRingHom (I.comap (ι K).toRingHom) = I := by
  apply le_antisymm Ideal.map_comap_le
  intro x hx
  obtain ⟨F, m, rfl⟩ := exists_mul_qInv K x
  have hF_mem : F ∈ I.comap (ι K).toRingHom := by
    change ι K F ∈ I
    have h1 : ι K F = (ι K F * qInv K ^ m) * ι K (conic K) ^ m := by
      rw [mul_assoc, mul_comm (qInv K ^ m), ← mul_pow, conic_mul_qInv, one_pow, mul_one]
    rw [h1]
    exact I.mul_mem_right _ hx
  rw [mul_comm]
  exact Ideal.mul_mem_left _ (qInv K ^ m) (Ideal.mem_map_of_mem _ hF_mem)

private theorem exists_pow_conic_mul_mem {K : Type} [Field K] {I0 : Ideal (P3 K)} {F : P3 K}
    (hF : ι K F ∈ Ideal.map (ι K).toRingHom I0) :
    ∃ k : ℕ, conic K ^ k * F ∈ I0 := by
  have hinj : Function.Injective (ι K) :=
    IsLocalization.injective (Loc K) (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero (conic_ne_zero K)))
  have hsum : ∀ x ∈ Ideal.map (ι K).toRingHom I0,
      ∃ (k : ℕ) (G : P3 K), G ∈ I0 ∧ ι K (conic K ^ k) * x = ι K G := by
    intro x hx
    rw [Ideal.map] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨0, a, ha, by simp⟩
    · exact ⟨0, 0, I0.zero_mem, by simp⟩
    · rintro u v _ _ ⟨k₁, G₁, hG₁, hu⟩ ⟨k₂, G₂, hG₂, hv⟩
      refine ⟨k₁ + k₂, conic K ^ k₂ * G₁ + conic K ^ k₁ * G₂,
        I0.add_mem (I0.mul_mem_left _ hG₁) (I0.mul_mem_left _ hG₂), ?_⟩
      rw [pow_add, map_mul, mul_add, map_add, map_mul, map_mul]
      calc
        ι K (conic K ^ k₁) * ι K (conic K ^ k₂) * u +
            ι K (conic K ^ k₁) * ι K (conic K ^ k₂) * v
            = ι K (conic K ^ k₂) * (ι K (conic K ^ k₁) * u) +
              ι K (conic K ^ k₁) * (ι K (conic K ^ k₂) * v) := by ring
        _ = ι K (conic K ^ k₂) * ι K G₁ + ι K (conic K ^ k₁) * ι K G₂ := by rw [hu, hv]
    · rintro w u _ ⟨k₁, G₁, hG₁, hu⟩
      obtain ⟨W, k₂, rfl⟩ := exists_mul_qInv K w
      refine ⟨k₁ + k₂, W * G₁, I0.mul_mem_left _ hG₁, ?_⟩
      have hq : ι K (conic K) ^ k₂ * qInv K ^ k₂ = 1 := by
        rw [← mul_pow, conic_mul_qInv, one_pow]
      change ι K (conic K ^ (k₁ + k₂)) * (ι K W * qInv K ^ k₂ * u) = ι K (W * G₁)
      rw [pow_add, map_mul, map_mul, map_pow (ι K) (conic K) k₂]
      calc
        ι K (conic K ^ k₁) * ι K (conic K) ^ k₂ * (ι K W * qInv K ^ k₂ * u)
            = ι K W * (ι K (conic K) ^ k₂ * qInv K ^ k₂) * (ι K (conic K ^ k₁) * u) := by ring
        _ = ι K W * ι K G₁ := by rw [hq, mul_one, hu]
  obtain ⟨k, G, hG, hEq⟩ := hsum (ι K F) hF
  rw [← map_mul] at hEq
  exact ⟨k, (hinj hEq).symm ▸ hG⟩

private theorem isUnit_multiset_prod {R : Type} [CommMonoid R] {f : Multiset R}
    (hf : ∀ a ∈ f, IsUnit a) : IsUnit f.prod := by
  induction f using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hf a (Multiset.mem_cons_self a s)).mul
      (ih fun b hb => hf b (Multiset.mem_cons_of_mem hb))

/-- Every invertible ideal of `Loc K` is principal. -/
theorem loc_invertible_principal (K : Type) [Field K] {I J : Ideal (Loc K)} {c : Loc K}
    (hc : c ≠ 0) (hIJ : I * J = Ideal.span {c}) : I.IsPrincipal := by
  classical
  have : NormalizationMonoid (P3 K) :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := P3 K)).toNormalizationMonoid
  have : NormalizedGCDMonoid (P3 K) := UniqueFactorizationMonoid.toNormalizedGCDMonoid (P3 K)
  have hconic_prime : Prime (conic K) := conic_prime K
  have hinj : Function.Injective (ι K) :=
    IsLocalization.injective (Loc K) (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero (conic_ne_zero K)))
  obtain ⟨C, mC, hC⟩ := exists_mul_qInv K c
  have hC0 : C ≠ 0 := by intro h0; rw [h0, map_zero, zero_mul] at hC; exact hc hC
  let I0 : Ideal (P3 K) := I.comap (ι K).toRingHom
  let J0 : Ideal (P3 K) := J.comap (ι K).toRingHom
  have hmap_I : Ideal.map (ι K).toRingHom I0 = I := map_comap_loc K I
  have hmap_J : Ideal.map (ι K).toRingHom J0 = J := map_comap_loc K J
  have hI0J0_map : Ideal.map (ι K).toRingHom (I0 * J0) = Ideal.span {ι K C} := by
    rw [Ideal.map_mul, hmap_I, hmap_J, hIJ, hC]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mul_mem_right (qInv K ^ mC) _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : ι K C = (ι K C * qInv K ^ mC) * ι K (conic K) ^ mC := by
        rw [mul_assoc, mul_comm (qInv K ^ mC), ← mul_pow, conic_mul_qInv, one_pow, mul_one]
      have hmem : (ι K C * qInv K ^ mC) * ι K (conic K) ^ mC ∈ Ideal.span {ι K C * qInv K ^ mC} :=
        Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      rwa [← h1] at hmem
  -- Split `C` into `conic K ^ rC * C'` with `¬ conic K ∣ C'` via prime factorization in UFD `P3 K`.
  have hfactorC : ∃ (r : ℕ) (C' : P3 K), C = conic K ^ r * C' ∧ ¬ conic K ∣ C' := by
    obtain ⟨f, hf_prime, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors C hC0
    have hsplit : ∀ (s : Multiset (P3 K)), (∀ p ∈ s, Prime p) →
        ∃ (r : ℕ) (D : P3 K), Associated (conic K ^ r * D) s.prod ∧ ¬ conic K ∣ D := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _
        exact ⟨0, 1, by simp, fun hd => hconic_prime.not_isUnit (isUnit_of_dvd_one hd)⟩
      | cons p s ih =>
        intro hs
        have hp : Prime p := hs p (Multiset.mem_cons_self p s)
        obtain ⟨r, D, hD_assoc, hD_ndvd⟩ := ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)
        by_cases hpc : conic K ∣ p
        · have hass_p : Associated (conic K) p :=
            associated_of_dvd_dvd hpc ((hconic_prime.irreducible.dvd_symm hp.irreducible) hpc)
          refine ⟨r + 1, D, ?_, hD_ndvd⟩
          rw [Multiset.prod_cons, pow_succ', mul_assoc]
          exact hass_p.mul_mul hD_assoc
        · refine ⟨r, p * D, ?_, fun hd => ?_⟩
          · rw [Multiset.prod_cons, mul_left_comm]
            exact Associated.mul_left p hD_assoc
          · rcases hconic_prime.dvd_or_dvd hd with h1 | h2
            · exact hpc h1
            · exact hD_ndvd h2
    obtain ⟨r, D, ⟨v, hv⟩, hD_ndvd⟩ := hsplit f hf_prime
    refine ⟨r, D * v.val * u.val, ?_, fun hd => ?_⟩
    · calc
        C = f.prod * u.val := hu.symm
        _ = (conic K ^ r * D * v.val) * u.val := by rw [hv]
        _ = conic K ^ r * (D * v.val * u.val) := by ring
    · rcases hconic_prime.dvd_or_dvd hd with h1 | h2
      · rcases hconic_prime.dvd_or_dvd h1 with hD | hv_dvd
        · exact hD_ndvd hD
        · exact hconic_prime.not_isUnit (isUnit_of_dvd_unit hv_dvd v.isUnit)
      · exact hconic_prime.not_isUnit (isUnit_of_dvd_unit h2 u.isUnit)
  obtain ⟨rC, C', hCC', hC'_ndvd⟩ := hfactorC
  have hC'0 : C' ≠ 0 := by intro h0; rw [h0, mul_zero] at hCC'; exact hC0 hCC'
  have hC'_dvd : ∀ x ∈ I0, ∀ y ∈ J0, C' ∣ x * y := by
    intro x hx y hy
    have hxy : ι K (x * y) ∈ Ideal.span {ι K C} := by
      rw [← hI0J0_map]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul hx hy)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hxy
    obtain ⟨W, k, rfl⟩ := exists_mul_qInv K w
    have hmul : ι K (x * y * conic K ^ k) = ι K (C' * (conic K ^ rC * W)) := by
      have hq : ι K (conic K) ^ k * qInv K ^ k = 1 := by rw [← mul_pow, conic_mul_qInv, one_pow]
      calc
        ι K (x * y * conic K ^ k) = ι K (x * y) * ι K (conic K) ^ k := by rw [map_mul, map_pow]
        _ = (ι K C * (ι K W * qInv K ^ k)) * ι K (conic K) ^ k := by rw [hw]
        _ = ι K C * ι K W * (ι K (conic K) ^ k * qInv K ^ k) := by ring
        _ = ι K (C' * (conic K ^ rC * W)) := by
          rw [hq, mul_one, hCC']; simp only [map_mul, map_pow]; ring
    have heq : x * y * conic K ^ k = C' * (conic K ^ rC * W) := hinj hmul
    have hdvd_pow : ∀ (t : ℕ) (U : P3 K), conic K ^ t ∣ C' * U → conic K ^ t ∣ U := by
      intro t
      induction t with
      | zero => intro U _; simp
      | succ t ih =>
        intro U hU
        have h1 : conic K ∣ C' * U := dvd_trans ⟨conic K ^ t, pow_succ' _ _⟩ hU
        rcases hconic_prime.dvd_or_dvd h1 with hbad | ⟨U', rfl⟩
        · exact absurd hbad hC'_ndvd
        · obtain ⟨Q, hQ⟩ := hU
          have h2 : conic K ^ t ∣ U' := ih U' ⟨Q, mul_left_cancel₀ (conic_ne_zero K) (by
            calc conic K * (C' * U') = C' * (conic K * U') := by ring
              _ = conic K ^ (t + 1) * Q := hQ
              _ = conic K * (conic K ^ t * Q) := by rw [pow_succ', mul_assoc])⟩
          obtain ⟨V, rfl⟩ := h2
          exact ⟨V, by rw [pow_succ', mul_assoc]⟩
    obtain ⟨Q, hQ⟩ := hdvd_pow k (conic K ^ rC * W) ⟨x * y, by rw [← heq, mul_comm]⟩
    refine ⟨Q, mul_left_cancel₀ (pow_ne_zero k (conic_ne_zero K)) ?_⟩
    calc
      conic K ^ k * (x * y) = x * y * conic K ^ k := mul_comm _ _
      _ = C' * (conic K ^ rC * W) := heq
      _ = C' * (conic K ^ k * Q) := by rw [hQ]
      _ = conic K ^ k * (C' * Q) := by ring
  have hC'_mem_map : ι K C' ∈ Ideal.map (ι K).toRingHom (I0 * J0) := by
    rw [hI0J0_map, Ideal.mem_span_singleton]
    refine ⟨qInv K ^ rC, ?_⟩
    rw [hCC', map_mul, map_pow, mul_comm (ι K (conic K) ^ rC), mul_assoc,
      ← mul_pow, conic_mul_qInv, one_pow, mul_one]
  obtain ⟨k0, hk0⟩ := exists_pow_conic_mul_mem hC'_mem_map
  obtain ⟨N, x, y, hx, hy, hxy_sum⟩ := exists_finset_mul_sum hk0
  let g : P3 K := Finset.univ.gcd x
  let h : P3 K := Finset.univ.gcd y
  have hgx (i : Fin N) : g ∣ x i := Finset.gcd_dvd (Finset.mem_univ i)
  have hhy (i : Fin N) : h ∣ y i := Finset.gcd_dvd (Finset.mem_univ i)
  choose x' hx' using hgx
  choose y' hy' using hhy
  have hgh_dvd : g * h ∣ conic K ^ k0 * C' := ⟨∑ i, x' i * y' i, by
    rw [hxy_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [hx' i, hy' i]; ring⟩
  obtain ⟨d, hd⟩ := hgh_dvd
  have hck0 : conic K ^ k0 * C' ≠ 0 := mul_ne_zero (pow_ne_zero k0 (conic_ne_zero K)) hC'0
  have hg0 : g ≠ 0 := by intro hz; rw [hz, zero_mul, zero_mul] at hd; exact hck0 hd
  have hh0 : h ≠ 0 := by intro hz; rw [hz, mul_zero, zero_mul] at hd; exact hck0 hd
  have hd0 : d ≠ 0 := by intro hz; rw [hz, mul_zero] at hd; exact hck0 hd
  have hd_loc_unit : IsUnit (ι K d) := by
    obtain ⟨f, hf_prime, hf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors d hd0
    have hfp : ∀ p ∈ f, IsUnit (ι K p) := by
      intro p hp_mem
      have hp : Prime p := hf_prime p hp_mem
      by_cases hpc : p ∣ conic K
      · obtain ⟨q, hq⟩ := hpc
        have hq' : ι K p * ι K q = ι K (conic K) := by rw [← map_mul, ← hq]
        have huq : IsUnit (ι K p * ι K q) := by
          rw [hq', ← conicUnit_val]; exact (conicUnit K).isUnit
        exact isUnit_of_mul_isUnit_left huq
      · exfalso
        have hpd : p ∣ d := dvd_trans (Multiset.dvd_prod hp_mem) hf_assoc.dvd
        have hexA : ∃ i, ¬ p ∣ x' i := by
          by_contra hall; push Not at hall
          have hgp : g * p ∣ g := Finset.dvd_gcd fun i _ => by
            obtain ⟨q, hq⟩ := hall i; exact ⟨q, by rw [hx' i, hq]; ring⟩
          obtain ⟨q, hq⟩ := hgp
          exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q,
            mul_left_cancel₀ hg0 (by rw [← mul_assoc, ← hq, mul_one])⟩)
        have hexB : ∃ j, ¬ p ∣ y' j := by
          by_contra hall; push Not at hall
          have hhp : h * p ∣ h := Finset.dvd_gcd fun j _ => by
            obtain ⟨q, hq⟩ := hall j; exact ⟨q, by rw [hy' j, hq]; ring⟩
          obtain ⟨q, hq⟩ := hhp
          exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q,
            mul_left_cancel₀ hh0 (by rw [← mul_assoc, ← hq, mul_one])⟩)
        obtain ⟨i, hi⟩ := hexA
        obtain ⟨j, hj⟩ := hexB
        obtain ⟨q, hq⟩ := hC'_dvd (x i) (hx i) (y j) (hy j)
        have hmul_eq : (g * h) * (conic K ^ k0 * (x' i * y' j)) = (g * h) * (d * q) := by
          calc
            (g * h) * (conic K ^ k0 * (x' i * y' j)) = conic K ^ k0 * ((g * x' i) * (h * y' j)) := by ring
            _ = conic K ^ k0 * (x i * y j) := by rw [← hx' i, ← hy' j]
            _ = (conic K ^ k0 * C') * q := by rw [hq]; ring
            _ = (g * h) * (d * q) := by rw [hd]; ring
        have hpd2 : p ∣ conic K ^ k0 * (x' i * y' j) :=
          dvd_trans hpd ⟨q, mul_left_cancel₀ (mul_ne_zero hg0 hh0) hmul_eq⟩
        rcases hp.dvd_or_dvd hpd2 with hpk | hxy'
        · exact hpc (hp.dvd_of_dvd_pow hpk)
        · rcases hp.dvd_or_dvd hxy' with h1 | h2
          · exact hi h1
          · exact hj h2
    have hprod_u : IsUnit (ι K f.prod) := by
      rw [map_multiset_prod]
      exact isUnit_multiset_prod fun a ha => by
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
        exact hfp p hp
    obtain ⟨u, hu⟩ := hf_assoc
    rw [← hu, map_mul]
    exact hprod_u.mul (u.isUnit.map (ι K))
  have hgd_mem : g * d ∈ I0 := by
    have hgd : g * d = ∑ i, y' i * x i := by
      apply mul_left_cancel₀ hh0
      calc
        h * (g * d) = g * h * d := by ring
        _ = conic K ^ k0 * C' := hd.symm
        _ = ∑ i, x i * y i := hxy_sum
        _ = ∑ i, x i * (h * y' i) := Finset.sum_congr rfl fun i _ => by rw [hy' i]
        _ = h * ∑ i, y' i * x i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hgd]
    exact I0.sum_mem fun i _ => I0.mul_mem_left (y' i) (hx i)
  have hg_mem_I : ι K g ∈ I := by
    obtain ⟨ud, hud⟩ := hd_loc_unit
    have hmem : ι K g * ι K d ∈ I := by rw [← map_mul]; exact hgd_mem
    have h1 : (ud⁻¹ : (Loc K)ˣ).val * (ι K g * ι K d) = ι K g := by
      rw [← hud, mul_left_comm, Units.inv_mul, mul_one]
    rw [← h1]
    exact I.mul_mem_left _ hmem
  have hsum_xy : ∑ i, x' i * y' i = d := by
    apply mul_left_cancel₀ (mul_ne_zero hg0 hh0)
    calc
      (g * h) * ∑ i, x' i * y' i = ∑ i, (g * x' i) * (h * y' i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, x i * y i := Finset.sum_congr rfl fun i _ => by rw [← hx' i, ← hy' i]
      _ = conic K ^ k0 * C' := hxy_sum.symm
      _ = (g * h) * d := hd
  refine ⟨⟨ι K g, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hg_mem_I)⟩⟩
  rw [← hmap_I, Ideal.map_le_iff_le_comap]
  intro z hz
  change ι K z ∈ Ideal.span {ι K g}
  rw [Ideal.mem_span_singleton]
  have hzg (j : Fin N) : g ∣ conic K ^ k0 * z * y' j := by
    obtain ⟨q, hq⟩ := hC'_dvd z hz (y j) (hy j)
    refine ⟨d * q, mul_left_cancel₀ hh0 ?_⟩
    calc
      h * (conic K ^ k0 * z * y' j) = conic K ^ k0 * (z * (h * y' j)) := by ring
      _ = conic K ^ k0 * (z * y j) := by rw [← hy' j]
      _ = (conic K ^ k0 * C') * q := by rw [hq]; ring
      _ = h * (g * (d * q)) := by rw [hd]; ring
  have hzd : g ∣ conic K ^ k0 * z * d := by
    rw [← hsum_xy, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [show conic K ^ k0 * z * (x' i * y' i) = x' i * (conic K ^ k0 * z * y' i) by ring]
      exact dvd_mul_of_dvd_right (hzg i) (x' i)
  obtain ⟨q, hq⟩ := hzd
  obtain ⟨ud, hud⟩ := hd_loc_unit
  refine ⟨qInv K ^ k0 * (ud⁻¹ : (Loc K)ˣ).val * ι K q, ?_⟩
  have hq_loc : ι K (conic K) ^ k0 * ι K z * ι K d = ι K g * ι K q := by
    have := congrArg (ι K) hq
    simpa only [map_mul, map_pow] using this
  have hcq : qInv K ^ k0 * ι K (conic K) ^ k0 = 1 := by
    rw [mul_comm, ← mul_pow, conic_mul_qInv, one_pow]
  calc
    ι K z = (qInv K ^ k0 * (ud⁻¹ : (Loc K)ˣ).val) * (ι K (conic K) ^ k0 * ι K z * ι K d) := by
      rw [← hud]
      calc
        ι K z = (qInv K ^ k0 * ι K (conic K) ^ k0) * ((ud⁻¹ : (Loc K)ˣ).val * ud.val) * ι K z := by
          rw [hcq, Units.inv_mul, one_mul, one_mul]
        _ = (qInv K ^ k0 * (ud⁻¹ : (Loc K)ˣ).val) * (ι K (conic K) ^ k0 * ι K z * ud.val) := by ring
    _ = (qInv K ^ k0 * (ud⁻¹ : (Loc K)ˣ).val) * (ι K g * ι K q) := by rw [hq_loc]
    _ = ι K g * (qInv K ^ k0 * (ud⁻¹ : (Loc K)ˣ).val * ι K q) := by ring

end UFDClassGroup
end
end CharTwo.PGL2.Cotner
