import CharTwo.ExampleSL3Diagonal
import CharTwo.InvariantNormal

/-! # Normality of the coordinate ring `R₆` and its diagonal subalgebra `Diag`

We prove that every UFD is integrally closed, deduce that `P5 K` is integrally closed,
and prove that `R6 K = K[x₀,x₁,x₂,y₀,y₁,y₂] / (x₀y₀ + x₁y₁ + x₂y₂)` is integrally closed
by intersecting the two affine charts `x₀ ≠ 0` and `x₁ ≠ 0` inside `FractionRing (R6 K)`.
Since `Diag K` is a graded direct summand satisfying `Diag_cancel`, `normal_of_cancel`
immediately yields `IsIntegrallyClosed (Diag K)`.
-/

namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false

open MvPolynomial

/-! ## Every UFD is integrally closed -/

private theorem prime_dvd_of_div_isIntegral {R : Type} [CommRing R] [IsDomain R]
    {a p : R} (hp : Prime p)
    (hz : IsIntegral R (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) p)) :
    p ∣ a := by
  obtain ⟨q, hq, hqz⟩ := hz
  change Polynomial.aeval _ q = 0 at hqz
  set n := q.natDegree
  set z : FractionRing R := algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) p
  have hp0 : algebraMap R (FractionRing R) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hp.ne_zero
  have hsum : (algebraMap R (FractionRing R) p) ^ n * Polynomial.aeval z q =
      algebraMap R (FractionRing R)
        (∑ i ∈ Finset.range (n + 1), q.coeff i * a ^ i * p ^ (n - i)) := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (algebraMap R (FractionRing R) p) ^ n =
        (algebraMap R (FractionRing R) p) ^ i * (algebraMap R (FractionRing R) p) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hin]
    have hzi : (algebraMap R (FractionRing R) p) ^ i * z ^ i =
        (algebraMap R (FractionRing R) a) ^ i := by
      rw [← mul_pow, mul_div_cancel₀ _ hp0]
    rw [Algebra.smul_def]
    calc (algebraMap R (FractionRing R) p) ^ n * (algebraMap R (FractionRing R) (q.coeff i) * z ^ i)
        = algebraMap R (FractionRing R) (q.coeff i) *
            ((algebraMap R (FractionRing R) p) ^ i * z ^ i) *
            (algebraMap R (FractionRing R) p) ^ (n - i) := by rw [hpow]; ring
      _ = algebraMap R (FractionRing R) (q.coeff i) * (algebraMap R (FractionRing R) a) ^ i *
            (algebraMap R (FractionRing R) p) ^ (n - i) := by rw [hzi]
      _ = algebraMap R (FractionRing R) (q.coeff i * a ^ i * p ^ (n - i)) := by
            simp only [map_mul, map_pow]
  rw [hqz, mul_zero] at hsum
  have hzero : ∑ i ∈ Finset.range (n + 1), q.coeff i * a ^ i * p ^ (n - i) = 0 :=
    IsFractionRing.injective R _ (by rw [← hsum, map_zero])
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    show q.coeff n = 1 from hq.leadingCoeff, one_mul] at hzero
  have hdvd_sum : p ∣ ∑ i ∈ Finset.range n, q.coeff i * a ^ i * p ^ (n - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hpos : 1 ≤ n - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hdvd_pow : p ∣ a ^ n := by
    have ha : a ^ n = -(∑ i ∈ Finset.range n, q.coeff i * a ^ i * p ^ (n - i)) :=
      eq_neg_of_add_eq_zero_right hzero
    rw [ha]
    exact dvd_neg.mpr hdvd_sum
  exact hp.dvd_of_dvd_pow hdvd_pow

theorem ufd_integrallyClosed (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  induction b using UniqueFactorizationMonoid.induction_on_prime generalizing a with
  | h₁ => exact absurd rfl hb0
  | h₂ u hu =>
    obtain ⟨u, rfl⟩ := hu
    have hu0 : algebraMap R (FractionRing R) (u : R) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr u.ne_zero
    refine ⟨a * (u⁻¹ : Rˣ), ?_⟩
    rw [eq_div_iff hu0, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
  | h₃ b' p hb' hp ih =>
    have hp0 : algebraMap R (FractionRing R) p ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hp.ne_zero
    have hb'0 : algebraMap R (FractionRing R) b' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hb'
    have hdiv_eq :
        (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) (p * b')) *
          algebraMap R (FractionRing R) b' =
        algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) p := by
      rw [map_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hb'0]
    have hzp : IsIntegral R (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) p) := by
      rw [← hdiv_eq]
      exact hz.mul isIntegral_algebraMap
    obtain ⟨a', rfl⟩ := prime_dvd_of_div_isIntegral hp hzp
    have hcancel :
        algebraMap R (FractionRing R) (p * a') / algebraMap R (FractionRing R) (p * b') =
        algebraMap R (FractionRing R) a' / algebraMap R (FractionRing R) b' := by
      rw [map_mul, map_mul, mul_div_mul_left _ _ hp0]
    rw [hcancel] at hz ⊢
    exact ih a' (mem_nonZeroDivisors_of_ne_zero hb') hz hb'

/-! ## Primality of `rx 0` in `R6 K` and coprimality with `rx 1` -/

variable (K : Type) [Field K]

private abbrev q5 : P5 K := X (1 : Fin 5) * X 3 + X 2 * X 4
private abbrev I5 : Ideal (P5 K) := Ideal.span {q5 K}

private def split3Fin5 : Fin 5 ≃ Option (Fin 4) where
  toFun
    | ⟨0, _⟩ => some 0
    | ⟨1, _⟩ => some 1
    | ⟨2, _⟩ => some 2
    | ⟨3, _⟩ => none
    | ⟨4, _⟩ => some 3
  invFun
    | none => 3
    | some ⟨0, _⟩ => 0
    | some ⟨1, _⟩ => 1
    | some ⟨2, _⟩ => 2
    | some ⟨3, _⟩ => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv o := by
    rcases o with _ | j
    · rfl
    · fin_cases j <;> rfl

private def poly5Equiv : P5 K ≃ₐ[K] Polynomial (MvPolynomial (Fin 4) K) :=
  (MvPolynomial.renameEquiv K split3Fin5).trans (MvPolynomial.optionEquivLeft K (Fin 4))

private theorem poly5Equiv_X (k : Fin 5) :
    poly5Equiv K (X k) = MvPolynomial.optionEquivLeft K (Fin 4) (X (split3Fin5 k)) := by
  simp only [poly5Equiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]

private theorem q5_irreducible : Irreducible (q5 K) := by
  have hq : poly5Equiv K (q5 K) =
      Polynomial.C (X (1 : Fin 4)) * Polynomial.X + Polynomial.C (X (2 : Fin 4) * X 3) := by
    rw [q5, map_add, map_mul, map_mul, poly5Equiv_X, poly5Equiv_X, poly5Equiv_X, poly5Equiv_X]
    change MvPolynomial.optionEquivLeft K (Fin 4) (X (some 1)) *
        MvPolynomial.optionEquivLeft K (Fin 4) (X none) +
        MvPolynomial.optionEquivLeft K (Fin 4) (X (some 2)) *
        MvPolynomial.optionEquivLeft K (Fin 4) (X (some 3)) = _
    rw [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_X_some, ← map_mul]
  have hirr : Irreducible (poly5Equiv K (q5 K)) := by
    rw [hq]
    refine irreducible_linear (prime_X_mv K 1) ?_
    rintro ⟨g, hg⟩
    have he := congrArg (MvPolynomial.eval (![0, 0, 1, 1] : Fin 4 → K)) hg
    simp at he
  refine ⟨fun hu => hirr.1 (hu.map (poly5Equiv K).toRingHom), fun x y hxy => ?_⟩
  rcases hirr.2 (by rw [hxy, map_mul]) with hx | hy
  · left
    have h' : IsUnit ((poly5Equiv K).symm ((poly5Equiv K) x)) := hx.map (poly5Equiv K).symm.toRingHom
    rwa [(poly5Equiv K).symm_apply_apply] at h'
  · right
    have h' : IsUnit ((poly5Equiv K).symm ((poly5Equiv K) y)) := hy.map (poly5Equiv K).symm.toRingHom
    rwa [(poly5Equiv K).symm_apply_apply] at h'

private theorem I5_isPrime : (I5 K).IsPrime := by
  have hp : Prime (q5 K) := (q5_irreducible K).prime
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp

private instance R5_domain : IsDomain (P5 K ⧸ I5 K) := by
  have : (I5 K).IsPrime := I5_isPrime K
  exact Ideal.Quotient.isDomain (I5 K)

/-- Evaluate `x₀ ↦ 0` and identify `(x₁, x₂, y₀, y₁, y₂)` with `(X 1, X 2, X 0, X 3, X 4)`. -/
private def p6ToP5Zero : P6 K →ₐ[K] P5 K :=
  MvPolynomial.aeval ![0, X (1 : Fin 5), X 2, X 0, X 3, X 4]

private def p5ToP6NoX0 : P5 K →ₐ[K] P6 K :=
  MvPolynomial.aeval ![py K 0, px K 1, px K 2, py K 1, py K 2]

private theorem p5ToP6_p6ToP5_sub (f : P6 K) :
    f - p5ToP6NoX0 K (p6ToP5Zero K f) ∈ Ideal.span {px K 0} := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = algebraMap K (P6 K) c from rfl, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact Ideal.zero_mem _
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, show f₁ + f₂ - (p5ToP6NoX0 K (p6ToP5Zero K f₁) +
        p5ToP6NoX0 K (p6ToP5Zero K f₂)) =
      (f₁ - p5ToP6NoX0 K (p6ToP5Zero K f₁)) + (f₂ - p5ToP6NoX0 K (p6ToP5Zero K f₂)) by ring]
    exact Ideal.add_mem _ h₁ h₂
  | mul_X p k hp =>
    rw [map_mul, map_mul]
    have hx : X k - p5ToP6NoX0 K (p6ToP5Zero K (X k)) ∈ Ideal.span {px K 0} := by
      fin_cases k
      · change X (0 : Fin 6) - p5ToP6NoX0 K (p6ToP5Zero K (X 0)) ∈ Ideal.span {px K 0}
        simp only [p6ToP5Zero, p5ToP6NoX0, aeval_X, Matrix.cons_val_zero, map_zero, sub_zero]
        exact Ideal.subset_span rfl
      · simp [p6ToP5Zero, p5ToP6NoX0, px, xIdx]
      · simp [p6ToP5Zero, p5ToP6NoX0, px, xIdx]
      · simp [p6ToP5Zero, p5ToP6NoX0, py, yIdx]
      · simp [p6ToP5Zero, p5ToP6NoX0, py, yIdx]
      · simp [p6ToP5Zero, p5ToP6NoX0, py, yIdx]
    have hsplit : p * X k - p5ToP6NoX0 K (p6ToP5Zero K p) * p5ToP6NoX0 K (p6ToP5Zero K (X k)) =
        (p - p5ToP6NoX0 K (p6ToP5Zero K p)) * X k +
          p5ToP6NoX0 K (p6ToP5Zero K p) * (X k - p5ToP6NoX0 K (p6ToP5Zero K (X k))) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hx)

private def modX0 : R6 K →ₐ[K] P5 K ⧸ I5 K :=
  Ideal.Quotient.liftₐ (qIdeal K) ((Ideal.Quotient.mkₐ K (I5 K)).comp (p6ToP5Zero K)) (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [AlgHom.comp_apply, map_mul, map_mul]
    have hq : p6ToP5Zero K (qPoly K) = q5 K := by
      simp [qPoly, q5, px, py, xIdx, yIdx, p6ToP5Zero]
    rw [hq, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
      zero_mul])

private theorem modX0_mk (f : P6 K) :
    modX0 K (mkR K f) = Ideal.Quotient.mkₐ K (I5 K) (p6ToP5Zero K f) := rfl

private theorem modX0_eq_zero_iff (a : R6 K) : modX0 K a = 0 ↔ rx K 0 ∣ a := by
  constructor
  · intro ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qIdeal K) a
    rw [modX0_mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (p5ToP6_p6ToP5_sub K f)
    have hq5 : p5ToP6NoX0 K (q5 K) = qPoly K - px K 0 * py K 0 := by
      simp only [q5, qPoly, p5ToP6NoX0, map_add, map_mul, aeval_X]
      change px K 1 * py K 1 + px K 2 * py K 2 = _
      ring
    have hf : f = px K 0 * v + (qPoly K - px K 0 * py K 0) * p5ToP6NoX0 K u := by
      calc f = (f - p5ToP6NoX0 K (p6ToP5Zero K f)) + p5ToP6NoX0 K (p6ToP5Zero K f) := by ring
        _ = px K 0 * v + p5ToP6NoX0 K (q5 K * u) := by rw [hv, hu]
        _ = px K 0 * v + (qPoly K - px K 0 * py K 0) * p5ToP6NoX0 K u := by rw [map_mul, hq5]
    refine ⟨mkR K (v - py K 0 * p5ToP6NoX0 K u), ?_⟩
    rw [hf, map_add, map_mul, map_mul, map_sub, show mkR K (qPoly K) = 0 from r_relation K]
    change rx K 0 * mkR K v + (0 - rx K 0 * ry K 0) * mkR K (p5ToP6NoX0 K u) = _
    rw [map_sub, map_mul]
    change _ = rx K 0 * (mkR K v - ry K 0 * mkR K (p5ToP6NoX0 K u))
    ring
  · rintro ⟨b, rfl⟩
    rw [map_mul]
    have h0 : modX0 K (rx K 0) = 0 := by
      change Ideal.Quotient.mkₐ K (I5 K) (p6ToP5Zero K (px K 0)) = 0
      simp [px, xIdx, p6ToP5Zero]
    rw [h0, zero_mul]

private theorem rx0_ne_zero : rx K 0 ≠ 0 := by
  intro h
  have hmem : px K 0 ∈ qIdeal K := Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have he := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 0] : Fin 6 → K)) hg
  simp [px, py, qPoly, xIdx, yIdx] at he

private theorem rx0_not_isUnit : ¬ IsUnit (rx K 0) := by
  intro hu
  obtain ⟨u, hu⟩ := hu
  have h0 : modX0 K (rx K 0) = 0 := (modX0_eq_zero_iff K (rx K 0)).mpr (dvd_refl _)
  have h1 : IsUnit (modX0 K (rx K 0)) := by
    rw [← hu]; exact (u.map (modX0 K).toMonoidHom).isUnit
  rw [h0] at h1
  exact not_isUnit_zero h1

theorem rx0_prime : Prime (rx K 0) := by
  refine ⟨rx0_ne_zero K, rx0_not_isUnit K, fun a b hab => ?_⟩
  have h0 : modX0 K (a * b) = 0 := (modX0_eq_zero_iff K _).mpr hab
  rw [map_mul, mul_eq_zero] at h0
  rcases h0 with ha | hb
  · exact Or.inl ((modX0_eq_zero_iff K a).mp ha)
  · exact Or.inr ((modX0_eq_zero_iff K b).mp hb)

private theorem not_rx0_dvd_rx1 : ¬ rx K 0 ∣ rx K 1 := by
  intro hd
  have h0 : modX0 K (rx K 1) = 0 := (modX0_eq_zero_iff K _).mpr hd
  change Ideal.Quotient.mkₐ K (I5 K) (p6ToP5Zero K (px K 1)) = 0 at h0
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h0
  have he := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0] : Fin 5 → K)) hg
  simp [px, xIdx, p6ToP5Zero, q5] at he

private theorem rx0_pow_dvd_of_mul_eq {m n : ℕ} {a b : R6 K}
    (h : rx K 0 ^ m * a = rx K 1 ^ n * b) : rx K 0 ^ m ∣ b := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    have hd : rx K 0 ∣ rx K 1 ^ n * b := ⟨rx K 0 ^ m * a, by rw [← h, pow_succ']; ring⟩
    have hnot : ¬ rx K 0 ∣ rx K 1 ^ n := fun hpow =>
      not_rx0_dvd_rx1 K ((rx0_prime K).dvd_of_dvd_pow hpow)
    have hdb : rx K 0 ∣ b := ((rx0_prime K).dvd_or_dvd hd).resolve_left hnot
    obtain ⟨b', rfl⟩ := hdb
    have h' : rx K 0 ^ m * a = rx K 1 ^ n * b' := by
      apply mul_left_cancel₀ (rx0_ne_zero K)
      calc rx K 0 * (rx K 0 ^ m * a) = rx K 0 ^ (m + 1) * a := by rw [pow_succ']; ring
        _ = rx K 1 ^ n * (rx K 0 * b') := h
        _ = rx K 0 * (rx K 1 ^ n * b') := by ring
    obtain ⟨c, rfl⟩ := ih h'
    exact ⟨c, by rw [pow_succ']; ring⟩

/-! ## The affine chart `x₀ ≠ 0` and the swap automorphism `x₀ ↔ x₁, y₀ ↔ y₁` -/

/-- Embedding `K[x₀, x₁, x₂, y₁, y₂] ↪ R₆`. -/
private def iota0 : P5 K →ₐ[K] R6 K :=
  (mkR K).comp ((polyEquivY0 K).symm.toAlgHom.comp (Polynomial.CAlgHom (R := K) (A := P5 K)))

private theorem iota0_X0 : iota0 K (X (0 : Fin 5)) = rx K 0 := by
  change mkR K ((polyEquivY0 K).symm (Polynomial.C (X (0 : Fin 5)))) = mkR K (px K 0)
  congr 1
  apply (polyEquivY0 K).injective
  rw [(polyEquivY0 K).apply_symm_apply]
  symm
  change polyEquivY0 K (X 0) = Polynomial.C (X 0)
  rw [polyEquivY0, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  exact MvPolynomial.optionEquivLeft_X_some K (Fin 5) 0

private theorem iota0_injective : Function.Injective (iota0 K) := by
  intro g₁ g₂ h
  suffices ∀ g : P5 K, iota0 K g = 0 → g = 0 by
    exact sub_eq_zero.mp (this (g₁ - g₂) (by rw [map_sub, h, sub_self]))
  intro g hg
  have hmem : (polyEquivY0 K).symm (Polynomial.C g) ∈ qIdeal K :=
    Ideal.Quotient.eq_zero_iff_mem.mp hg
  obtain ⟨h', hh'⟩ := Ideal.mem_span_singleton.mp hmem
  have hp := congrArg (polyEquivY0 K) hh'
  rw [(polyEquivY0 K).apply_symm_apply, map_mul, polyEquivY0_qPoly] at hp
  set u : Polynomial (P5 K) := polyEquivY0 K h'
  set L : Polynomial (P5 K) :=
    Polynomial.C (X (0 : Fin 5) : P5 K) * Polynomial.X +
      Polynomial.C (X (1 : Fin 5) * X 3 + X 2 * X 4 : P5 K)
  have hLdeg : L.natDegree = 1 := by
    have h1 : (Polynomial.C (X (0 : Fin 5) : P5 K) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ (prime_X_mv K 0).ne_zero
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C, h1]; decide),
      h1]
  have hLne : L ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hLdeg; exact zero_ne_one hLdeg
  by_cases hu : u = 0
  · rw [hu, mul_zero] at hp
    exact Polynomial.C_eq_zero.mp hp
  · have hdeg := congrArg Polynomial.natDegree hp
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hLne hu, hLdeg] at hdeg
    omega

private theorem rx0_pow_mul_mem_iota0_range (r : R6 K) :
    ∃ (k : ℕ) (c : P5 K), iota0 K c = rx K 0 ^ k * r := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qIdeal K) r
  set u : Polynomial (P5 K) := polyEquivY0 K f
  suffices ∀ v : Polynomial (P5 K),
      ∃ (k : ℕ) (c : P5 K), iota0 K c = rx K 0 ^ k * mkR K ((polyEquivY0 K).symm v) by
    simpa [u] using this u
  intro v
  induction v using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨k₁, c₁, hc₁⟩ := hp
    obtain ⟨k₂, c₂, hc₂⟩ := hq
    refine ⟨max k₁ k₂,
      X (0 : Fin 5) ^ (max k₁ k₂ - k₁) * c₁ + X (0 : Fin 5) ^ (max k₁ k₂ - k₂) * c₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, iota0_X0, hc₁, hc₂, map_add, map_add, mul_add]
    have h1 : rx K 0 ^ (max k₁ k₂ - k₁) * (rx K 0 ^ k₁ * mkR K ((polyEquivY0 K).symm p)) =
        rx K 0 ^ max k₁ k₂ * mkR K ((polyEquivY0 K).symm p) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
    have h2 : rx K 0 ^ (max k₁ k₂ - k₂) * (rx K 0 ^ k₂ * mkR K ((polyEquivY0 K).symm q)) =
        rx K 0 ^ max k₁ k₂ * mkR K ((polyEquivY0 K).symm q) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
    rw [h1, h2]
  | monomial n p =>
    have hpeX (k : Fin 6) :
        polyEquivY0 K (X k) = MvPolynomial.optionEquivLeft K (Fin 5) (X (splitY0 k)) := by
      simp only [polyEquivY0, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X]
    have hX : mkR K ((polyEquivY0 K).symm Polynomial.X) = ry K 0 := by
      congr 1
      apply (polyEquivY0 K).injective
      rw [(polyEquivY0 K).apply_symm_apply]
      symm
      change polyEquivY0 K (X 3) = Polynomial.X
      rw [hpeX]
      exact MvPolynomial.optionEquivLeft_X_none K (Fin 5)
    have hrel : rx K 0 * ry K 0 = iota0 K (-(X (1 : Fin 5) * X 3 + X 2 * X 4)) := by
      have h0 : rx K 0 * ry K 0 + rx K 1 * ry K 1 + rx K 2 * ry K 2 = 0 := r_relation K
      have hq : iota0 K (X (1 : Fin 5) * X 3 + X 2 * X 4) =
          rx K 1 * ry K 1 + rx K 2 * ry K 2 := by
        change mkR K ((polyEquivY0 K).symm (Polynomial.C (X 1 * X 3 + X 2 * X 4))) =
          mkR K (px K 1 * py K 1 + px K 2 * py K 2)
        congr 1
        apply (polyEquivY0 K).injective
        rw [(polyEquivY0 K).apply_symm_apply]
        symm
        rw [px, py, px, py, map_add, map_mul, map_mul, hpeX, hpeX, hpeX, hpeX]
        change MvPolynomial.optionEquivLeft K (Fin 5) (X (some 1)) *
            MvPolynomial.optionEquivLeft K (Fin 5) (X (some 3)) +
            MvPolynomial.optionEquivLeft K (Fin 5) (X (some 2)) *
            MvPolynomial.optionEquivLeft K (Fin 5) (X (some 4)) = _
        rw [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_X_some,
          MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_X_some,
          ← map_mul, ← map_mul, ← map_add]
      rw [map_neg, hq]
      exact eq_neg_of_add_eq_zero_left (by linear_combination h0)
    refine ⟨n, p * (-(X (1 : Fin 5) * X 3 + X 2 * X 4)) ^ n, ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, hX]
    rw [← hrel, mul_pow]
    change iota0 K p * (rx K 0 ^ n * ry K 0 ^ n) = rx K 0 ^ n * (iota0 K p * ry K 0 ^ n)
    ring

private theorem integral_clear_rx0 (z : FractionRing (R6 K)) (hz : IsIntegral (R6 K) z) :
    ∃ (m : ℕ) (b : R6 K),
      algebraMap (R6 K) (FractionRing (R6 K)) (rx K 0 ^ m) * z =
        algebraMap (R6 K) (FractionRing (R6 K)) b := by
  let g : P5 K →+* FractionRing (R6 K) :=
    (algebraMap (R6 K) (FractionRing (R6 K))).comp (iota0 K).toRingHom
  have hg : Function.Injective g := (IsFractionRing.injective (R6 K) _).comp (iota0_injective K)
  let F : FractionRing (P5 K) →+* FractionRing (R6 K) := IsFractionRing.lift hg
  have hF_alg (p : P5 K) :
      F (algebraMap (P5 K) (FractionRing (P5 K)) p) =
        algebraMap (R6 K) (FractionRing (R6 K)) (iota0 K p) :=
    IsFractionRing.lift_algebraMap hg p
  have hF_surj : Function.Surjective F := by
    intro w
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (R6 K) w
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨k₁, a₁, ha₁⟩ := rx0_pow_mul_mem_iota0_range K a
    obtain ⟨k₂, b₁, hb₁⟩ := rx0_pow_mul_mem_iota0_range K b
    set k := max k₁ k₂
    let a' : P5 K := X (0 : Fin 5) ^ (k - k₁) * a₁
    let b' : P5 K := X (0 : Fin 5) ^ (k - k₂) * b₁
    have ha' : iota0 K a' = rx K 0 ^ k * a := by
      simp only [a', map_mul, map_pow, iota0_X0, ha₁, ← mul_assoc, ← pow_add]
      rw [show k - k₁ + k₁ = k from Nat.sub_add_cancel (le_max_left k₁ k₂)]
    have hb' : iota0 K b' = rx K 0 ^ k * b := by
      simp only [b', map_mul, map_pow, iota0_X0, hb₁, ← mul_assoc, ← pow_add]
      rw [show k - k₂ + k₂ = k from Nat.sub_add_cancel (le_max_right k₁ k₂)]
    have hrxk : algebraMap (R6 K) (FractionRing (R6 K)) (rx K 0 ^ k) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (R6 K) _)).mpr (pow_ne_zero k (rx0_ne_zero K))
    refine ⟨algebraMap (P5 K) (FractionRing (P5 K)) a' /
        algebraMap (P5 K) (FractionRing (P5 K)) b', ?_⟩
    rw [map_div₀, hF_alg, hF_alg, ha', hb', map_mul, map_mul, mul_div_mul_left _ _ hrxk]
  obtain ⟨q, hq, hqz⟩ := hz
  change Polynomial.aeval z q = 0 at hqz
  set n := q.natDegree
  have hM : ∃ M : ℕ, ∀ i ∈ Finset.range n, ∃ c : P5 K, iota0 K c = rx K 0 ^ M * q.coeff i := by
    let M₀ := (Finset.range n).sup fun j => (rx0_pow_mul_mem_iota0_range K (q.coeff j)).choose
    refine ⟨M₀, fun i hi => ?_⟩
    set k := (rx0_pow_mul_mem_iota0_range K (q.coeff i)).choose
    obtain ⟨c, hc⟩ := (rx0_pow_mul_mem_iota0_range K (q.coeff i)).choose_spec
    have hle : k ≤ M₀ :=
      Finset.le_sup (f := fun j => (rx0_pow_mul_mem_iota0_range K (q.coeff j)).choose) hi
    refine ⟨X (0 : Fin 5) ^ (M₀ - k) * c, ?_⟩
    rw [map_mul, map_pow, iota0_X0, hc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨M, hM⟩ := hM
  set w : FractionRing (R6 K) := algebraMap (R6 K) (FractionRing (R6 K)) (rx K 0 ^ M) * z
  obtain ⟨w', hw'⟩ := hF_surj w
  have hw'_int : IsIntegral (P5 K) w' := by
    let coeffP5 : ℕ → P5 K := fun i =>
      if h : i < n then
        X (0 : Fin 5) ^ (M * (n - i) - M) * (hM i (Finset.mem_range.mpr h)).choose
      else 0
    have hcoeffP5 (i : ℕ) (hi : i < n) :
        iota0 K (coeffP5 i) = rx K 0 ^ (M * (n - i)) * q.coeff i := by
      simp only [coeffP5, dite_eq_left hi, map_mul, map_pow, iota0_X0,
        (hM i (Finset.mem_range.mpr hi)).choose_spec, ← mul_assoc, ← pow_add]
      have hge : M ≤ M * (n - i) := Nat.le_mul_of_pos_right M (Nat.sub_pos_of_lt hi)
      rw [Nat.sub_add_cancel hge]
    let Q : Polynomial (P5 K) :=
      Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (coeffP5 i) * Polynomial.X ^ i
    refine ⟨Q, ?_, ?_⟩
    · have hsum_deg : (∑ i ∈ Finset.range n, Polynomial.C (coeffP5 i) * Polynomial.X ^ i).degree <
          (Polynomial.X ^ n : Polynomial (P5 K)).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi =>
          (Polynomial.degree_C_mul_X_pow_le i (coeffP5 i)).trans_lt
            (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
      exact (Polynomial.monic_X_pow n).add_of_left hsum_deg
    · change Polynomial.aeval w' Q = 0
      apply F.injective
      rw [map_zero]
      have hmap : F (Polynomial.aeval w' Q) =
          (algebraMap (R6 K) (FractionRing (R6 K)) (rx K 0 ^ M)) ^ n * Polynomial.aeval z q := by
        simp only [Q, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
          show q.coeff n = 1 from hq.leadingCoeff, one_smul, mul_add, Finset.mul_sum]
        rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hin : i < n := Finset.mem_range.mp hi
          rw [Algebra.smul_def, hF_alg, hcoeffP5 i hin, hw', mul_pow, map_mul, map_pow, map_pow,
            ← pow_mul, ← pow_mul]
          have hmul_eq : M * n = M * (n - i) + M * i := by
            rw [← mul_add, Nat.sub_add_cancel (le_of_lt hin)]
          rw [hmul_eq, pow_add]
          ring
        · rw [hw', mul_pow, map_pow]
      rw [hmap, hqz, mul_zero]
  have : IsIntegrallyClosed (P5 K) := ufd_integrallyClosed (P5 K)
  obtain ⟨c, hc⟩ := (isIntegrallyClosed_iff (FractionRing (P5 K))).mp inferInstance hw'_int
  refine ⟨M, iota0 K c, ?_⟩
  change w = _
  rw [← hw', ← hc, hF_alg]

/-- The swap automorphism `x₀ ↔ x₁`, `y₀ ↔ y₁` of `R6 K`. -/
private def swap01Idx : Fin 6 ≃ Fin 6 where
  toFun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 4
    | ⟨4, _⟩ => 3
    | ⟨5, _⟩ => 5
  invFun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 4
    | ⟨4, _⟩ => 3
    | ⟨5, _⟩ => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def swap01 : R6 K ≃ₐ[K] R6 K := by
  let f : R6 K →ₐ[K] R6 K :=
    Ideal.Quotient.liftₐ (qIdeal K) ((mkR K).comp (MvPolynomial.renameEquiv K swap01Idx).toAlgHom)
      (by
        intro p hp
        obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
        rw [AlgHom.comp_apply, map_mul, map_mul]
        have hq : MvPolynomial.renameEquiv K swap01Idx (qPoly K) = qPoly K := by
          simp only [qPoly, px, py, xIdx, yIdx, map_add, map_mul,
            MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, swap01Idx]
          change X 1 * X 4 + X 0 * X 3 + X 2 * X 5 = X 0 * X 3 + X 1 * X 4 + X 2 * X 5
          ring
        change mkR K (MvPolynomial.renameEquiv K swap01Idx (qPoly K)) * _ = 0
        rw [hq, show mkR K (qPoly K) = 0 from r_relation K, zero_mul])
  have hinv : ∀ a : R6 K, f (f a) = a := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qIdeal K) a
    change mkR K (MvPolynomial.renameEquiv K swap01Idx
      (MvPolynomial.renameEquiv K swap01Idx p)) = mkR K p
    congr 1
    simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
    have hcomp : (⇑swap01Idx ∘ ⇑swap01Idx : Fin 6 → Fin 6) = id := funext fun k => by
      fin_cases k <;> rfl
    rw [hcomp, MvPolynomial.rename_id]
    rfl
  exact AlgEquiv.ofAlgHom f f (AlgHom.ext hinv) (AlgHom.ext hinv)

private theorem swap01_rx0 : swap01 K (rx K 0) = rx K 1 := by
  change mkR K (MvPolynomial.renameEquiv K swap01Idx (px K 0)) = mkR K (px K 1)
  simp [px, xIdx, swap01Idx]

private theorem swap01_rx1 : swap01 K (rx K 1) = rx K 0 := by
  change mkR K (MvPolynomial.renameEquiv K swap01Idx (px K 1)) = mkR K (px K 0)
  simp [px, xIdx, swap01Idx]

/-! ## Normality of `R6 K` and `Diag K` -/

instance R6_normal : IsIntegrallyClosed (R6 K) := by
  rw [isIntegrallyClosed_iff (FractionRing (R6 K))]
  intro z hz
  obtain ⟨m, b, hb⟩ := integral_clear_rx0 K z hz
  let gS : R6 K →+* FractionRing (R6 K) :=
    (algebraMap (R6 K) (FractionRing (R6 K))).comp (swap01 K).toRingHom
  have hgS : Function.Injective gS :=
    (IsFractionRing.injective (R6 K) _).comp (swap01 K).injective
  let S : FractionRing (R6 K) →+* FractionRing (R6 K) := IsFractionRing.lift hgS
  have hS_alg (a : R6 K) :
      S (algebraMap (R6 K) (FractionRing (R6 K)) a) =
        algebraMap (R6 K) (FractionRing (R6 K)) (swap01 K a) :=
    IsFractionRing.lift_algebraMap hgS a
  have hSz_int : IsIntegral (R6 K) (S z) :=
    hz.map_of_comp_eq (swap01 K).toRingHom S (RingHom.ext fun x => (hS_alg x).symm)
  obtain ⟨n, a', ha'⟩ := integral_clear_rx0 K (S z) hSz_int
  have hSS : ∀ w : FractionRing (R6 K), S (S w) = w := by
    intro w
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (R6 K) w
    rw [map_div₀, map_div₀, hS_alg, hS_alg, hS_alg, hS_alg]
    have hinv (x : R6 K) : swap01 K (swap01 K x) = x := by
      have : (swap01 K).symm = swap01 K := rfl
      rw [← this]; exact (swap01 K).symm_apply_apply x
    rw [hinv, hinv]
  have ha : algebraMap (R6 K) (FractionRing (R6 K)) (rx K 1 ^ n) * z =
      algebraMap (R6 K) (FractionRing (R6 K)) (swap01 K a') := by
    have h := congrArg S ha'
    rw [map_mul, hS_alg, hS_alg, hSS, map_pow, swap01_rx0] at h
    exact h
  have hmul : rx K 0 ^ m * swap01 K a' = rx K 1 ^ n * b := by
    apply IsFractionRing.injective (R6 K) (FractionRing (R6 K))
    rw [map_mul, map_mul, ← ha, ← hb]
    ring
  obtain ⟨c, hc⟩ := rx0_pow_dvd_of_mul_eq K hmul
  have hrxm : algebraMap (R6 K) (FractionRing (R6 K)) (rx K 0 ^ m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (R6 K) _)).mpr (pow_ne_zero m (rx0_ne_zero K))
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ hrxm
  rw [← map_mul, ← hc, hb]

instance Diag_normal : IsIntegrallyClosed (Diag K) :=
  normal_of_cancel (Diag K).val (fun _ _ h => Subtype.ext h) (fun a b hb hab => by
    have hmem : a * b.val ∈ Diag K := by
      obtain ⟨c, hc⟩ := hab
      exact hc ▸ c.prop
    exact ⟨⟨a, Diag_cancel K a b hb hmem⟩, rfl⟩)

end
end CharTwo.SL3
