import CharTwo.FormalSum
import CharTwo.VertexChangeGrading
import CharTwo.VertexNormalize
import CharTwo.VertexDualityLocal
import ExtensionA204.FaceAndDoubleRees
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Graded Hilbert Series, Palindromic Numerators, Cone Degree, and Regularity

This module establishes the general commutative-algebraic machinery for Section 11.1
(Poincaré series, `inputs/cohomology.tex` lines 3174–3213):

1. Formal Hilbert series `hilbSeries G : Formal.Series ℤ` (`MvPowerSeries Unit ℤ`)
   of a positively graded `K`-algebra `G : Regular.Grading (algebraMap K R) H`.
2. Unbounded homogeneous free bases `FreeBasis` over a regular homogeneous system of
   parameters `r : σ → R` of degree `d > 0`, giving the Hilbert numerator identity
   `(1 - t^d)^|σ| * hilbSeries G = ofPoly (numPolyZ w)` with `numPoly w ∈ ℕ[X]`
   counting `finrank K (R ⧸ (r))_k`.
3. Transfer of palindromicity, exact socle degree `e * m - a`, and the Artinian
   Gorenstein multiplication pairing `PairingAt K s H (e * m - a)` from any symmetric
   reference presentation (including rescaled presentations!) to ANY homogeneous system
   of parameters `s` of degree `e > 0` (in particular `e = 2`), via
   `Presentation.change_grading` and polynomial degree comparison.
4. Standard-graded cones `S = k[Z]`: linear Noether normalization `P₁ = k[ℓ₁,…,ℓ_m] ↪ S`,
   degree-2 square parameters `ℓ_i^2 ∈ S² ⊆ A_Z ⊆ S`, cone degree `deg Z` proved via
   the graded sandwich `f · S ⊆ M ⊆ S` to equal `[Frac S : Frac P₁]`, Frobenius
   invariance `[Frac S² : Frac P₂] = [Frac S : Frac P₁]` over perfect char-2 `K`,
   and the exact formula `h(1) = [Frac A_Z : Frac S²] * deg Z`.
5. Castelnuovo–Mumford regularity from local cohomology concentration and canonical shift.
-/

noncomputable section

namespace CharTwo.Extension2C.PoincareAlgebra

open MvPolynomial CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Transfer
open CharTwo.ExtensionA204.FaceAndDoubleRees

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem subtype_heq {α : Type} {p q : α → Prop} {a b : α} {ha : p a} {hb : q b}
    (hpq : ∀ x, p x ↔ q x) (hab : a = b) :
    HEq (⟨a, ha⟩ : Subtype p) (⟨b, hb⟩ : Subtype q) := by
  subst hab
  have hpq' : p = q := funext fun x => propext (hpq x)
  subst hpq'
  rfl

private theorem finsupp_finset_sum_apply {α β γ : Type} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx _ => simp [Finset.sum_insert hx]

private theorem add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp [mul_comm]
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 : Nat.choose (n + 1 + 1) (k + 1 + 1) =
          Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      have hsum : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      nlinarith

/-! ## Section 1: Formal Series, Polynomial Embedding, and `(1 - t^d)^m` Inversion -/

section FormalSeriesAlgebra

/-- The indeterminate `t` in `Formal.Series ℤ = MvPowerSeries Unit ℤ`. -/
def seriesT : Formal.Series ℤ := MvPowerSeries.X ()

/-- The embedding `ℤ[X] → Formal.Series ℤ` placing `p.coeff q` at `Finsupp.single () q`. -/
def ofPoly (p : Polynomial ℤ) : Formal.Series ℤ :=
  Formal.sum (fun q : ℕ => p.coeff q) id Formal.locallyFinite_id

@[simp]
theorem ofPoly_coeff (p : Polynomial ℤ) (q : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () q) (ofPoly p) = p.coeff q :=
  Formal.coefficient_id (fun k => p.coeff k) q

theorem unit_finsupp_eq_single (a : Unit →₀ ℕ) : a = Finsupp.single () (a ()) := by
  ext
  simp

theorem ofPoly_coeff_general (p : Polynomial ℤ) (a : Unit →₀ ℕ) :
    MvPowerSeries.coeff a (ofPoly p) = p.coeff (a ()) := by
  conv_lhs => rw [unit_finsupp_eq_single a]
  exact ofPoly_coeff p (a ())

theorem ofPoly_injective : Function.Injective ofPoly := by
  intro p q h
  ext n
  have := congrArg (MvPowerSeries.coeff (Finsupp.single () n)) h
  simpa only [ofPoly_coeff] using this

theorem ofPoly_zero : ofPoly 0 = 0 := by
  apply Formal.ext
  intro q
  simp [ofPoly_coeff]

theorem ofPoly_one : ofPoly 1 = 1 := by
  apply Formal.ext
  intro q
  rw [ofPoly_coeff, Polynomial.coeff_one, MvPowerSeries.coeff_one]
  by_cases hq : q = 0
  · subst hq; simp
  · have hne : Finsupp.single () q ≠ 0 := by
      intro h
      have := Finsupp.ext_iff.mp h ()
      simp [hq] at this
    rw [ite_eq_right hq, ite_eq_right hne]

theorem ofPoly_add (p q : Polynomial ℤ) : ofPoly (p + q) = ofPoly p + ofPoly q := by
  apply Formal.ext
  intro n
  rw [ofPoly_coeff, map_add, ofPoly_coeff, ofPoly_coeff, Polynomial.coeff_add]

theorem ofPoly_sub (p q : Polynomial ℤ) : ofPoly (p - q) = ofPoly p - ofPoly q := by
  apply Formal.ext
  intro n
  rw [ofPoly_coeff, map_sub, ofPoly_coeff, ofPoly_coeff, Polynomial.coeff_sub]

theorem ofPoly_X_pow (d : ℕ) : ofPoly (Polynomial.X ^ d) = seriesT ^ d := by
  apply Formal.ext
  intro q
  rw [ofPoly_coeff, Polynomial.coeff_X_pow]
  have hpow : seriesT ^ d = MvPowerSeries.monomial (Finsupp.single () d) (1 : ℤ) := by
    change (MvPowerSeries.X () : MvPowerSeries Unit ℤ) ^ d = _
    rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [hpow, MvPowerSeries.coeff_monomial]
  by_cases h : q = d
  · subst h; simp
  · have hne : Finsupp.single () q ≠ Finsupp.single () d := by
      intro heq
      have := Finsupp.ext_iff.mp heq ()
      simp [h] at this
    rw [ite_eq_right h, ite_eq_right hne]

theorem ofPoly_mul (p q : Polynomial ℤ) : ofPoly (p * q) = ofPoly p * ofPoly q := by
  apply Formal.ext
  intro n
  rw [ofPoly_coeff, Polynomial.coeff_mul, MvPowerSeries.coeff_mul]
  let e : {x : (Unit →₀ ℕ) × (Unit →₀ ℕ) // x ∈ Finset.antidiagonal (Finsupp.single () n)} ≃
      {x : ℕ × ℕ // x ∈ Finset.antidiagonal n} :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨(a (), b ()), by
        rw [Finset.mem_antidiagonal] at h ⊢
        have := Finsupp.ext_iff.mp h ()
        simpa using this⟩
      invFun := fun ⟨⟨i, j⟩, h⟩ => ⟨(Finsupp.single () i, Finsupp.single () j), by
        rw [Finset.mem_antidiagonal] at h ⊢
        rw [← Finsupp.single_add, h]⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ => by
        ext <;> simp [← unit_finsupp_eq_single]
      right_inv := fun ⟨⟨i, j⟩, _⟩ => by
        ext; simp }
  symm
  rw [← Finset.sum_attach (Finset.antidiagonal (Finsupp.single () n)),
      ← Finset.sum_attach (Finset.antidiagonal n)]
  refine Fintype.sum_equiv e _ _ fun ⟨⟨a, b⟩, _⟩ => ?_
  change MvPowerSeries.coeff a (ofPoly p) * MvPowerSeries.coeff b (ofPoly q) =
    p.coeff (a ()) * q.coeff (b ())
  rw [ofPoly_coeff_general, ofPoly_coeff_general]

/-- Ring homomorphism version of `ofPoly`. -/
def ofPolyHom : Polynomial ℤ →+* Formal.Series ℤ where
  toFun := ofPoly
  map_one' := ofPoly_one
  map_mul' := ofPoly_mul
  map_zero' := ofPoly_zero
  map_add' := ofPoly_add

theorem ofPoly_pow (p : Polynomial ℤ) (m : ℕ) : ofPoly (p ^ m) = (ofPoly p) ^ m :=
  map_pow ofPolyHom p m

/-- The geometric series `∑_{k ≥ 0} t^{d * k}` in `Formal.Series ℤ`. -/
def geomSeries (d : ℕ) : Formal.Series ℤ :=
  Formal.sum (fun q : ℕ => if d ∣ q then (1 : ℤ) else 0) id Formal.locallyFinite_id

@[simp]
theorem geomSeries_coeff (d q : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () q) (geomSeries d) = if d ∣ q then 1 else 0 :=
  Formal.coefficient_id _ q

theorem coeff_mul_series_single (f g : Formal.Series ℤ) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () n) (f * g) =
      ∑ x ∈ Finset.antidiagonal n,
        MvPowerSeries.coeff (Finsupp.single () x.1) f *
          MvPowerSeries.coeff (Finsupp.single () x.2) g := by
  rw [MvPowerSeries.coeff_mul]
  let e : {x : (Unit →₀ ℕ) × (Unit →₀ ℕ) // x ∈ Finset.antidiagonal (Finsupp.single () n)} ≃
      {x : ℕ × ℕ // x ∈ Finset.antidiagonal n} :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨(a (), b ()), by
        rw [Finset.mem_antidiagonal] at h ⊢
        have := Finsupp.ext_iff.mp h ()
        simpa using this⟩
      invFun := fun ⟨⟨i, j⟩, h⟩ => ⟨(Finsupp.single () i, Finsupp.single () j), by
        rw [Finset.mem_antidiagonal] at h ⊢
        rw [← Finsupp.single_add, h]⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ => by
        ext <;> simp [← unit_finsupp_eq_single]
      right_inv := fun ⟨⟨i, j⟩, _⟩ => by
        ext; simp }
  rw [← Finset.sum_attach (Finset.antidiagonal (Finsupp.single () n)),
      ← Finset.sum_attach (Finset.antidiagonal n)]
  refine Fintype.sum_equiv e _ _ fun ⟨⟨a, b⟩, _⟩ => ?_
  change MvPowerSeries.coeff a f * MvPowerSeries.coeff b g =
    MvPowerSeries.coeff (Finsupp.single () (a ())) f *
      MvPowerSeries.coeff (Finsupp.single () (b ())) g
  rw [← unit_finsupp_eq_single a, ← unit_finsupp_eq_single b]

theorem one_sub_pow_mul_geomSeries {d : ℕ} (hd : 0 < d) :
    (1 - seriesT ^ d) * geomSeries d = 1 := by
  have h1 : (1 - seriesT ^ d : Formal.Series ℤ) = ofPoly (1 - Polynomial.X ^ d) := by
    rw [ofPoly_sub, ofPoly_one, ofPoly_X_pow]
  rw [h1]
  apply Formal.ext
  intro n
  rw [coeff_mul_series_single]
  have hone : MvPowerSeries.coeff (Finsupp.single () n) (1 : Formal.Series ℤ) =
      if n = 0 then 1 else 0 := by
    rw [← ofPoly_one, ofPoly_coeff, Polynomial.coeff_one]
  rw [hone]
  have hterm : ∀ x ∈ Finset.antidiagonal n,
      MvPowerSeries.coeff (Finsupp.single () x.1) (ofPoly (1 - Polynomial.X ^ d)) *
        MvPowerSeries.coeff (Finsupp.single () x.2) (geomSeries d) =
      (if x.1 = 0 then (if d ∣ x.2 then (1 : ℤ) else 0) else 0) -
        (if x.1 = d then (if d ∣ x.2 then (1 : ℤ) else 0) else 0) := by
    intro x _
    rw [ofPoly_coeff, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      geomSeries_coeff]
    have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    by_cases h0 : x.1 = 0
    · simp [h0, hd0.symm]
    · by_cases hxd : x.1 = d
      · simp only [hxd, ite_eq_right hd0]
        split_ifs <;> ring
      · simp [h0, hxd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hs0 : (∑ x ∈ Finset.antidiagonal n, if x.1 = 0 then (if d ∣ x.2 then (1 : ℤ) else 0) else 0) =
      if d ∣ n then 1 else 0 := by
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro x hx hne
      have h1 : x.1 ≠ 0 := by
        intro h
        apply hne
        rw [Finset.mem_antidiagonal] at hx
        ext
        · exact h
        · omega
      simp [h1]
    · intro h
      exact (h (Finset.mem_antidiagonal.mpr (zero_add n))).elim
  have hsd : (∑ x ∈ Finset.antidiagonal n, if x.1 = d then (if d ∣ x.2 then (1 : ℤ) else 0) else 0) =
      if d ≤ n then (if d ∣ n - d then 1 else 0) else 0 := by
    by_cases hle : d ≤ n
    · rw [ite_eq_left hle, Finset.sum_eq_single (d, n - d)]
      · simp
      · intro x hx hne
        have h1 : x.1 ≠ d := by
          intro h
          apply hne
          rw [Finset.mem_antidiagonal] at hx
          ext
          · exact h
          · omega
        simp [h1]
      · intro h
        exact (h (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hle))).elim
    · rw [ite_eq_right hle]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have h1 : x.1 ≠ d := by omega
      simp [h1]
  rw [hs0, hsd]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ d ≤ 0 := by omega
    simp [hnot]
  · rw [ite_eq_right hn0]
    by_cases hle : d ≤ n
    · rw [ite_eq_left hle]
      have hdvd_iff : d ∣ n - d ↔ d ∣ n := by
        constructor
        · intro h
          have h1 := dvd_add h (dvd_refl d)
          rwa [Nat.sub_add_cancel hle] at h1
        · intro h
          exact Nat.dvd_sub h (dvd_refl d)
      by_cases hdvd : d ∣ n
      · rw [ite_eq_left hdvd, ite_eq_left (hdvd_iff.mpr hdvd), sub_self]
      · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd (hdvd_iff.mp h)), sub_self]
    · rw [ite_eq_right hle, sub_zero]
      have hndvd : ¬ d ∣ n := fun hdvd => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
      simp [hndvd]

/-- Product of `|S|` copies of `geomSeries d`, counting exponent vectors on `S` of weighted degree `q`. -/
def geomFinset (d : ℕ) {σ : Type} (S : Finset σ) : Formal.Series ℤ :=
  (geomSeries d) ^ S.card

theorem geomFinset_coeff {σ : Type} [DecidableEq σ] (d : ℕ) (hd : 0 < d) (S : Finset σ) (q : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () q) (geomFinset d S) =
      (Nat.card {a : σ →₀ ℕ // a.support ⊆ S ∧ d * Finsupp.degree a = q} : ℤ) := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty =>
    rw [geomFinset, Finset.card_empty, pow_zero]
    have h1 : MvPowerSeries.coeff (Finsupp.single () q) (1 : Formal.Series ℤ) =
        if q = 0 then 1 else 0 := by
      rw [← ofPoly_one, ofPoly_coeff, Polynomial.coeff_one]
    rw [h1]
    by_cases hq : q = 0
    · subst hq
      rw [ite_eq_left rfl]
      let : Unique {a : σ →₀ ℕ // a.support ⊆ ∅ ∧ d * Finsupp.degree a = 0} :=
        { default := ⟨0, by simp, by simp⟩
          uniq := fun ⟨a, ha, _⟩ => Subtype.ext (by
            ext i
            by_contra hne
            exact Finset.notMem_empty i (ha (Finsupp.mem_support_iff.mpr hne))) }
      rw [Nat.card_unique, Nat.cast_one]
    · rw [ite_eq_right hq]
      let : IsEmpty {a : σ →₀ ℕ // a.support ⊆ ∅ ∧ d * Finsupp.degree a = q} :=
        ⟨fun ⟨a, ha, hdeg⟩ => by
          have ha0 : a = 0 := by
            ext i
            by_contra hne
            exact Finset.notMem_empty i (ha (Finsupp.mem_support_iff.mpr hne))
          rw [ha0, map_zero, mul_zero] at hdeg
          exact hq hdeg.symm⟩
      let : Fintype {a : σ →₀ ℕ // a.support ⊆ ∅ ∧ d * Finsupp.degree a = q} := Fintype.ofIsEmpty
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero]
  | @insert i S hi ih =>
    rw [geomFinset, Finset.card_insert_of_notMem hi, pow_succ', coeff_mul_series_single]
    have hsum : ∑ x ∈ Finset.antidiagonal q,
        MvPowerSeries.coeff (Finsupp.single () x.1) (geomSeries d) *
          MvPowerSeries.coeff (Finsupp.single () x.2) ((geomSeries d) ^ S.card) =
        ∑ x ∈ Finset.antidiagonal q,
          ((if d ∣ x.1 then 1 else 0) *
            Nat.card {a : σ →₀ ℕ // a.support ⊆ S ∧ d * Finsupp.degree a = x.2} : ℤ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change MvPowerSeries.coeff (Finsupp.single () x.1) (geomSeries d) *
          MvPowerSeries.coeff (Finsupp.single () x.2) (geomFinset d S) = _
      rw [geomSeries_coeff, ih x.2]
    rw [hsum]
    let T := {a : σ →₀ ℕ // a.support ⊆ insert i S ∧ d * Finsupp.degree a = q}
    let P (x : ℕ × ℕ) := {a : σ →₀ ℕ // a.support ⊆ S ∧ d * Finsupp.degree a = x.2}
    have hfinP : ∀ x : ℕ × ℕ, Finite (P x) := fun x => by
      refine Finite.of_injective
        (fun a : P x => (fun j : ↥S => (⟨a.val j.val, by
          have hle : a.val j.val ≤ Finsupp.degree a.val := Finsupp.le_degree j.val a.val
          have hle2 : d * a.val j.val ≤ q + x.2 := by nlinarith [a.property.2]
          nlinarith⟩ : Fin (q + x.2 + 1)))) ?_
      intro a b hab
      apply Subtype.ext
      ext j
      by_cases hj : j ∈ S
      · exact congrArg (fun f : ↥S → Fin (q + x.2 + 1) => (f ⟨j, hj⟩).val) hab
      · have ha0 : a.val j = 0 := by
          by_contra hne
          exact hj (a.property.1 (Finsupp.mem_support_iff.mpr hne))
        have hb0 : b.val j = 0 := by
          by_contra hne
          exact hj (b.property.1 (Finsupp.mem_support_iff.mpr hne))
        rw [ha0, hb0]
    let Q := Σ x : {x : ℕ × ℕ // x ∈ Finset.antidiagonal q ∧ d ∣ x.1}, P x.val
    let e : T ≃ Q :=
      { toFun := fun ⟨a, hsupp, hdeg⟩ =>
          have hdecomp : a = Finsupp.single i (a i) + a.erase i := (Finsupp.single_add_erase i a).symm
          have hdeg_add : Finsupp.degree a = a i + Finsupp.degree (a.erase i) := by
            conv_lhs => rw [hdecomp]
            rw [map_add, Finsupp.degree_single]
          have hanti : (d * a i, d * Finsupp.degree (a.erase i)) ∈ Finset.antidiagonal q := by
            rw [Finset.mem_antidiagonal, ← mul_add, ← hdeg_add, hdeg]
          have herase_supp : (a.erase i).support ⊆ S := by
            intro j hj
            rw [Finsupp.support_erase, Finset.mem_erase] at hj
            exact (Finset.mem_insert.mp (hsupp hj.2)).resolve_left hj.1
          ⟨⟨(d * a i, d * Finsupp.degree (a.erase i)), hanti, dvd_mul_right d (a i)⟩,
            ⟨a.erase i, herase_supp, rfl⟩⟩
        invFun := fun ⟨⟨⟨x1, x2⟩, hanti, hx1⟩, ⟨b, hb_supp, hb_deg⟩⟩ =>
          let a := Finsupp.single i (x1 / d) + b
          have hsupp : a.support ⊆ insert i S := by
            intro j hj
            rcases Finset.mem_union.mp (Finsupp.support_add hj) with h1 | h2
            · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
              exact Finset.mem_insert_self i S
            · exact Finset.mem_insert_of_mem (hb_supp h2)
          have hdeg : d * Finsupp.degree a = q := by
            rw [map_add, Finsupp.degree_single, mul_add, Nat.mul_div_cancel' hx1, hb_deg]
            exact Finset.mem_antidiagonal.mp hanti
          ⟨a, hsupp, hdeg⟩
        left_inv := fun ⟨a, _, _⟩ => by
          apply Subtype.ext
          simp only [Nat.mul_div_right _ hd]
          exact Finsupp.single_add_erase i a
        right_inv := fun ⟨⟨⟨x1, x2⟩, hanti, hx1⟩, ⟨b, hb_supp, hb_deg⟩⟩ => by
          have hb_i : b i = 0 := by
            by_contra hne
            exact hi (hb_supp (Finsupp.mem_support_iff.mpr hne))
          have hai : (Finsupp.single i (x1 / d) + b) i = x1 / d := by
            simp [hb_i]
          have her : (Finsupp.single i (x1 / d) + b).erase i = b := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hb_i]
            · simp [Finsupp.erase_ne hji]
          apply Sigma.ext
          · apply Subtype.ext
            ext
            · simp [hai, Nat.mul_div_cancel' hx1]
            · simp [her, hb_deg]
          · exact subtype_heq (fun _ => by simp [her, hb_deg]) her }
    have hfinIdx : Finite {x : ℕ × ℕ // x ∈ Finset.antidiagonal q ∧ d ∣ x.1} :=
      Finite.of_injective (fun x => (⟨x.val, x.property.1⟩ : ↥(Finset.antidiagonal q)))
        (fun _ _ h => Subtype.ext (congrArg (fun y : ↥(Finset.antidiagonal q) => y.val) h))
    have hcardT : Nat.card T =
        ∑ x ∈ (Finset.antidiagonal q).filter (fun x => d ∣ x.1), Nat.card (P x) := by
      rw [Nat.card_congr e]
      let : Fintype {x : ℕ × ℕ // x ∈ Finset.antidiagonal q ∧ d ∣ x.1} := Fintype.ofFinite _
      let (x : ℕ × ℕ) : Fintype (P x) := Fintype.ofFinite (P x)
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hcard_eq : ∀ x : {x : ℕ × ℕ // x ∈ Finset.antidiagonal q ∧ d ∣ x.1},
          Fintype.card (P x.val) = Nat.card (P x.val) := fun x => (Nat.card_eq_fintype_card).symm
      simp_rw [hcard_eq]
      let eSub : {x : ℕ × ℕ // x ∈ Finset.antidiagonal q ∧ d ∣ x.1} ≃
          ↥((Finset.antidiagonal q).filter (fun x => d ∣ x.1)) :=
        { toFun := fun ⟨x, h⟩ => ⟨x, Finset.mem_filter.mpr h⟩
          invFun := fun ⟨x, h⟩ => ⟨x, Finset.mem_filter.mp h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv eSub (fun x => Nat.card (P x.val)) (fun x => Nat.card (P x.val))
        (fun _ => rfl)]
      exact Finset.sum_coe_sort ((Finset.antidiagonal q).filter (fun x => d ∣ x.1))
        (fun x => Nat.card (P x))
    rw [hcardT, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : d ∣ x.1 <;> simp [hx, P]

theorem geomPow_coeff {σ : Type} [Fintype σ] (d : ℕ) (hd : 0 < d) (q : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () q) ((geomSeries d) ^ Fintype.card σ) =
      (Nat.card {a : σ →₀ ℕ // d * Finsupp.degree a = q} : ℤ) := by
  classical
  have h1 := geomFinset_coeff (σ := σ) d hd Finset.univ q
  rw [geomFinset, Finset.card_univ] at h1
  rw [h1]
  congr 1
  refine Nat.card_congr
    { toFun := fun ⟨a, _, h⟩ => ⟨a, h⟩
      invFun := fun ⟨a, h⟩ => ⟨a, Finset.subset_univ _, h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Stars-and-bars: `|{a : σ →₀ ℕ // Finsupp.degree a = q}| = C(q + |σ| - 1, |σ| - 1)` when `|σ| > 0`. -/
theorem card_finsupp_degree_eq_choose {σ : Type} [Fintype σ] (hσ : 0 < Fintype.card σ) (q : ℕ) :
    Nat.card {a : σ →₀ ℕ // Finsupp.degree a = q} = Nat.choose (q + (Fintype.card σ - 1)) (Fintype.card σ - 1) := by
  classical
  have h1 : ∀ (n q : ℕ), 0 < n →
      MvPowerSeries.coeff (Finsupp.single () q) ((geomSeries 1) ^ n) =
        (Nat.choose (q + (n - 1)) (n - 1) : ℤ) := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ m ih =>
      intro q _
      cases m with
      | zero =>
        simp [geomSeries_coeff]
      | succ k =>
        rw [pow_succ', coeff_mul_series_single]
        have hsum : ∑ x ∈ Finset.antidiagonal q,
            MvPowerSeries.coeff (Finsupp.single () x.1) (geomSeries 1) *
              MvPowerSeries.coeff (Finsupp.single () x.2) ((geomSeries 1) ^ (k + 1)) =
            ∑ i ∈ Finset.range (q + 1), (Nat.choose (i + k) k : ℤ) := by
          let eR : Finset.range (q + 1) ≃ Finset.antidiagonal q :=
            { toFun := fun ⟨i, hi⟩ => ⟨(q - i, i), Finset.mem_antidiagonal.mpr (by
                rw [Finset.mem_range] at hi; omega)⟩
              invFun := fun ⟨⟨x1, x2⟩, hx⟩ => ⟨x2, Finset.mem_range.mpr (by
                rw [Finset.mem_antidiagonal] at hx; omega)⟩
              left_inv := fun ⟨i, hi⟩ => rfl
              right_inv := fun ⟨⟨x1, x2⟩, hx⟩ => by
                apply Subtype.ext
                change (q - x2, x2) = (x1, x2)
                rw [Finset.mem_antidiagonal] at hx
                exact Prod.ext (by omega) rfl }
          rw [← Finset.sum_coe_sort (Finset.antidiagonal q),
              ← Finset.sum_coe_sort (Finset.range (q + 1))]
          symm
          refine Fintype.sum_equiv eR _ _ fun ⟨i, hi⟩ => ?_
          change (Nat.choose (i + k) k : ℤ) =
            MvPowerSeries.coeff (Finsupp.single () (q - i)) (geomSeries 1) *
              MvPowerSeries.coeff (Finsupp.single () i) ((geomSeries 1) ^ (k + 1))
          rw [geomSeries_coeff, ite_eq_left (one_dvd _), one_mul, ih i (Nat.succ_pos k)]
          simp
        rw [hsum, ← Nat.cast_sum]
        congr 1
        simp only [Nat.add_sub_cancel]
        -- Hockey-stick identity: `∑_{i=0}^q C(i + k, k) = C(q + k + 1, k + 1)`.
        clear hsum
        induction q with
        | zero => simp
        | succ q ihq =>
          rw [Finset.sum_range_succ, ihq]
          have hch : Nat.choose (q + 1 + (k + 1)) (k + 1) =
              Nat.choose (q + (k + 1)) k + Nat.choose (q + (k + 1)) (k + 1) := by
            simpa only [show q + 1 + (k + 1) = (q + (k + 1)) + 1 by omega] using
              Nat.choose_succ_succ (q + (k + 1)) k
          have heq1 : q + 1 + k = q + (k + 1) := by omega
          rw [heq1, hch, add_comm]
  have h2 := geomPow_coeff (σ := σ) 1 (by decide) q
  rw [h1 (Fintype.card σ) q hσ] at h2
  have hcard_eq : Nat.card {a : σ →₀ ℕ // 1 * Finsupp.degree a = q} =
      Nat.card {a : σ →₀ ℕ // Finsupp.degree a = q} := by
    refine Nat.card_congr
      { toFun := fun ⟨a, h⟩ => ⟨a, by simpa using h⟩
        invFun := fun ⟨a, h⟩ => ⟨a, by simpa using h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_eq] at h2
  exact_mod_cast h2.symm

end FormalSeriesAlgebra

/-! ## Section 2: Unbounded Free Bases, Hilbert Series, and Numerator Polynomial -/

section HilbertSeries

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R] {H : ℤ → R → Prop}

/-- Formal Hilbert series `∑_{q ≥ 0} (dim_K R_q) t^q` of a positively graded `K`-algebra. -/
def hilbSeries (G : Grading (algebraMap K R) H) : Formal.Series ℤ :=
  Formal.sum (fun q : ℕ => (Module.finrank K (G.part (q : ℤ)) : ℤ)) id Formal.locallyFinite_id

@[simp]
theorem hilbSeries_coeff (G : Grading (algebraMap K R) H) (q : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () q) (hilbSeries G) =
      (Module.finrank K (G.part (q : ℤ)) : ℤ) :=
  Formal.coefficient_id _ q

/-- A homogeneous free polynomial basis of `R` over `K[r_i]` (`deg r_i = d`),
without the upper degree bound `w b ≤ (d - 1) * |σ|` required by `Free.Presentation`. -/
structure FreeBasis (K : Type) [Field K] [Algebra K R] (H : ℤ → R → Prop)
    (d : ℕ) (w : B → ℕ) (r : σ → R) (g : B → R) : Prop where
  pos : 0 < d
  parameter (i : σ) : H d (r i)
  generator (b : B) : H (w b) (g b)
  independent : LinearIndependent K (word r g)
  spanning : words K r g = ⊤

theorem _root_.CharTwo.Vertex.Free.Presentation.toFreeBasis
    {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R} [Fintype σ]
    (P : Presentation K H d w r g) : FreeBasis K H d w r g :=
  ⟨P.pos, P.parameter, P.generator, P.independent, P.spanning⟩

/-- Build a `FreeBasis` from ANY regular homogeneous system of parameters `r : σ → R`
with finite-dimensional quotient `R ⧸ (r)`, with no upper bound on residue degrees. -/
theorem freeBasis_of_regular [Fintype σ] [DecidableEq σ]
    (G : Grading (algebraMap K R) H) {d : ℕ} {r : σ → R}
    (hd : 0 < d) (hr : ∀ i, H d (r i))
    [Module.Finite K (R ⧸ generated r Finset.univ)]
    (hchain : Regular.Chain r ∅) :
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R),
      FreeBasis K H d w r g ∧
      Independent (algebraMap K R) r g ∧
      (∀ x, ∃ c : B → K, x - ∑ b, algebraMap K R (c b) * g b ∈ generated r Finset.univ) := by
  obtain ⟨n, hn⟩ := G.quotient_bound hr
  obtain ⟨B, hB, g, w, _, hg, hi, hs⟩ := bounded_residue G hn
  exact ⟨B, hB, w, g,
    ⟨hd, hr, hg, independent_of_regular hchain hi, span_of_residue G hd hr hg hs⟩,
    hi, hs⟩

/-- Build a `FreeBasis` from a regular sequence + `PairingAt` at degree `N`,
giving an explicit weight involution `τ : B ≃ B`. -/
theorem freeBasis_of_pairingAt [Nontrivial R] [Fintype σ] [DecidableEq σ]
    (G : Grading (algebraMap K R) H) {d N : ℕ} {r : σ → R}
    (hd : 0 < d) (hr : ∀ i, H d (r i))
    [Module.Finite K (R ⧸ generated r Finset.univ)]
    (hchain : Regular.Chain r ∅) (hpair : PairingAt K r H N) :
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R),
      FreeBasis K H d w r g ∧
      Independent (algebraMap K R) r g ∧
      (∀ x, ∃ c : B → K, x - ∑ b, algebraMap K R (c b) * g b ∈ generated r Finset.univ) ∧
      (∀ b, w b ≤ N) ∧
      (∃ τ : B ≃ B, ∀ j, w j + w (τ j) = N) := by
  obtain ⟨B, hB, g, w, hw, hg, hi, hs⟩ := bounded_residue G (G.top_of_pairing_at hpair)
  obtain ⟨τ, hτ⟩ := complementary G hg hi hs hpair
  exact ⟨B, hB, w, g,
    ⟨hd, hr, hg, independent_of_regular hchain hi, span_of_residue G hd hr hg hs⟩,
    hi, hs, hw, ⟨τ, hτ⟩⟩

/-- The `ℕ`-coefficient Hilbert numerator polynomial `h(t) = ∑_{b ∈ B} t^{w(b)}`. -/
def numPoly [Fintype B] (w : B → ℕ) : Polynomial ℕ :=
  ∑ b : B, Polynomial.X ^ (w b)

/-- The `ℤ`-cast of `numPoly w`. -/
def numPolyZ [Fintype B] (w : B → ℕ) : Polynomial ℤ :=
  (numPoly w).map (Nat.castRingHom ℤ)

theorem numPoly_coeff [Fintype B] (w : B → ℕ) (k : ℕ) :
    (numPoly w).coeff k = (Finset.univ.filter (fun b : B => w b = k)).card := by
  classical
  unfold numPoly
  change (Polynomial.lcoeff ℕ k) (∑ b : B, Polynomial.X ^ (w b)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : w b = k
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem numPolyZ_coeff [Fintype B] (w : B → ℕ) (k : ℕ) :
    (numPolyZ w).coeff k = ((numPoly w).coeff k : ℤ) := by
  simp [numPolyZ]

theorem numPoly_eval_one [Fintype B] (w : B → ℕ) :
    (numPoly w).eval 1 = Fintype.card B := by
  unfold numPoly
  change Polynomial.evalRingHom 1 (∑ b : B, Polynomial.X ^ (w b)) = _
  rw [map_sum]
  simp

theorem numPolyZ_eval_one [Fintype B] (w : B → ℕ) :
    (numPolyZ w).eval 1 = (Fintype.card B : ℤ) := by
  rw [numPolyZ, Polynomial.eval_map, show (1 : ℤ) = (Nat.castRingHom ℤ) (1 : ℕ) from rfl,
    Polynomial.eval₂_at_apply, numPoly_eval_one]
  rfl

theorem numPoly_natDegree_eq_of_involution [Fintype B] {w : B → ℕ} {N : ℕ}
    (hb0 : ∃ b : B, w b = 0) (hτ : ∃ τ : B ≃ B, ∀ j, w j + w (τ j) = N) :
    (numPoly w).natDegree = N ∧
    (numPoly w).coeff N = (numPoly w).coeff 0 ∧
    (∀ k ≤ N, (numPoly w).coeff (N - k) = (numPoly w).coeff k) ∧
    (numPoly w).reverse = numPoly w := by
  classical
  obtain ⟨b0, hb0⟩ := hb0
  obtain ⟨τ, hτ⟩ := hτ
  have hle : ∀ b : B, w b ≤ N := fun b => by have := hτ b; omega
  have hdeg_le : (numPoly w).natDegree ≤ N := by
    unfold numPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    rw [Polynomial.natDegree_X_pow]
    exact hle b
  have hsym : ∀ k ≤ N, (numPoly w).coeff (N - k) = (numPoly w).coeff k := by
    intro k hk
    rw [numPoly_coeff, numPoly_coeff]
    refine Finset.card_bij (fun b _ => τ b) (fun b hb => ?_) (fun b₁ _ b₂ _ h => τ.injective h)
      (fun b hb => ?_)
    · rw [Finset.mem_filter] at hb ⊢
      have := hτ b
      exact ⟨Finset.mem_univ _, by omega⟩
    · rw [Finset.mem_filter] at hb
      refine ⟨τ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, τ.apply_symm_apply b⟩
      have := hτ (τ.symm b)
      rw [τ.apply_symm_apply] at this
      omega
  have hN_pos : 0 < (numPoly w).coeff N := by
    rw [numPoly_coeff]
    refine Finset.card_pos.mpr ⟨τ b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have := hτ b0
    omega
  have hdeg_eq : (numPoly w).natDegree = N :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (Nat.ne_of_gt hN_pos))
  refine ⟨hdeg_eq, ?_, hsym, ?_⟩
  · simpa using hsym 0 (Nat.zero_le N)
  · ext k
    rw [Polynomial.coeff_reverse, hdeg_eq]
    by_cases hk : k ≤ N
    · rw [Polynomial.revAt_le hk]
      exact hsym k hk
    · have hrev : Polynomial.revAt N k = k := by
        dsimp [Polynomial.revAt]
        exact ite_eq_right hk
      rw [hrev]

namespace FreeBasis

variable {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}

/-- The `K`-basis of `R` indexed by `Key σ B = B × (σ →₀ ℕ)`. -/
def basis (FB : FreeBasis K H d w r g) : Module.Basis (Key σ B) K R :=
  Module.Basis.mk FB.independent FB.spanning.ge

@[simp]
theorem basis_apply (FB : FreeBasis K H d w r g) (k : Key σ B) :
    FB.basis k = word r g k := Module.Basis.mk_apply _ _ k

theorem term (FB : FreeBasis K H d w r g) (G : Grading (algebraMap K R) H) (k : Key σ B) :
    H (weight d w k) (word r g k) :=
  word_grade G FB.parameter FB.generator k

theorem project_repr (FB : FreeBasis K H d w r g) (G : Grading (algebraMap K R) H)
    (q : ℤ) (x : R) (k : Key σ B) :
    FB.basis.repr (G.proj q x) k =
      if q = (weight d w k : ℤ) then FB.basis.repr x k else 0 := by
  classical
  have hx_sum : x = ∑ i ∈ (FB.basis.repr x).support, FB.basis.repr x i • word r g i := by
    have hlin := FB.basis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    conv_lhs => rw [← hlin]
    refine Finset.sum_congr rfl fun i _ => by rw [FB.basis_apply]
  have he : G.proj q x = ∑ i ∈ (FB.basis.repr x).support,
      (if q = (weight d w i : ℤ) then FB.basis.repr x i else 0) • word r g i := by
    conv_lhs => rw [hx_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [G.smul, G.on_pure (FB.term G i)]
    split_ifs <;> simp
  rw [he, map_sum, finsupp_finset_sum_apply]
  have h1 : ∀ i ∈ (FB.basis.repr x).support,
      FB.basis.repr ((if q = (weight d w i : ℤ) then FB.basis.repr x i else 0) • word r g i) k =
      if i = k then (if q = (weight d w k : ℤ) then FB.basis.repr x k else 0) else 0 := by
    intro i _
    rw [map_smul, ← FB.basis_apply, FB.basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [Finset.sum_congr rfl h1]
  by_cases hk : k ∈ (FB.basis.repr x).support
  · rw [Finset.sum_ite_eq' _ k, ite_eq_left hk]
  · rw [Finset.sum_ite_eq' _ k, ite_eq_right hk]
    have h0 : FB.basis.repr x k = 0 := Finsupp.notMem_support_iff.mp hk
    rw [h0]
    split_ifs <;> rfl

/-- Homogeneous piece `G.part q` has a `K`-basis indexed by `{k : Key σ B // weight d w k = q}`. -/
def partBasis (FB : FreeBasis K H d w r g) (G : Grading (algebraMap K R) H) (q : ℕ) :
    Module.Basis {k : Key σ B // weight d w k = q} K (G.part (q : ℤ)) := by
  classical
  refine Module.Basis.mk
    (v := fun k => ⟨word r g k.val,
      Eq.mp (congrArg (fun n : ℕ => H (n : ℤ) (word r g k.val)) k.property) (FB.term G k.val)⟩) ?_ ?_
  · rw [linearIndependent_iff']
    intro S c hc i hi
    have hc' : ∑ k ∈ S, c k • word r g k.val = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
        congrArg Subtype.val hc
    have hli := linearIndependent_iff'.mp
      (FB.independent.comp (Subtype.val : {k : Key σ B // weight d w k = q} → Key σ B)
        Subtype.val_injective)
    exact hli S c hc' i hi
  · intro ⟨x, hx⟩ _
    have hEq : x = ∑ k ∈ (FB.basis.repr x).support, FB.basis.repr x k • word r g k := by
      have hlin := FB.basis.linearCombination_repr x
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      conv_lhs => rw [← hlin]
      refine Finset.sum_congr rfl fun k _ => by rw [FB.basis_apply]
    have hmem : ∀ k ∈ (FB.basis.repr x).support, weight d w k = q := by
      intro k hk
      have hpr := FB.project_repr G q x k
      rw [G.fixed hx] at hpr
      by_contra hne
      have hne' : (q : ℤ) ≠ (weight d w k : ℤ) := by omega
      rw [ite_eq_right hne'] at hpr
      exact Finsupp.mem_support_iff.mp hk hpr
    have hx' : (⟨x, hx⟩ : G.part (q : ℤ)) =
        ∑ k ∈ (FB.basis.repr x).support.attach,
          FB.basis.repr x k.val •
            (⟨word r g k.val, by
              change H (q : ℤ) _; rw [← hmem k.val k.property]; exact FB.term G k.val⟩ : G.part (q : ℤ)) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      conv_lhs => rw [hEq]
      exact (Finset.sum_attach _ (fun k => FB.basis.repr x k • word r g k)).symm
    rw [hx']
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨k.val, hmem k.val k.property⟩, rfl⟩

theorem part_finrank [Fintype σ] [Fintype B] (FB : FreeBasis K H d w r g)
    (G : Grading (algebraMap K R) H) (q : ℕ) :
    Module.finrank K (G.part (q : ℤ)) = Nat.card {k : Key σ B // weight d w k = q} := by
  have hfin : Finite {k : Key σ B // weight d w k = q} := by
    have h1 := Transfer.finite_slice (σ := σ) FB.pos w q
    refine Finite.of_injective (fun k : {k : Key σ B // weight d w k = q} =>
      (⟨k.val, le_of_eq k.property⟩ : Transfer.Slice (weight d w) q)) ?_
    intro a b h
    exact Subtype.ext (congrArg (fun x : Transfer.Slice (weight d w) q => x.val) h)
  let := Fintype.ofFinite {k : Key σ B // weight d w k = q}
  rw [Module.finrank_eq_card_basis (FB.partBasis G q), Nat.card_eq_fintype_card]

theorem zero_shift [Nontrivial R] (FB : FreeBasis K H d w r g)
    (G : Grading (algebraMap K R) H) : ∃ b : B, w b = 0 := by
  by_contra! hn
  have hx : H 0 1 := by simpa only [map_one] using G.scalar 1
  apply one_ne_zero (α := R)
  apply FB.basis.repr.injective
  ext ⟨b, a⟩
  have he := FB.project_repr G 0 1 (b, a)
  have hne : (0 : ℤ) ≠ (weight d w ((b, a) : Key σ B) : ℤ) := by
    have := hn b
    simp only [weight]
    omega
  rw [G.fixed hx, ite_eq_right hne] at he
  rw [map_zero]
  exact he

theorem coeff_zero_eq_one_of_connected [Nontrivial R] [Fintype σ] [Fintype B]
    (FB : FreeBasis K H d w r g) (G : Grading (algebraMap K R) H) (hc : Connected K H) :
    (numPoly w).coeff 0 = 1 := by
  have hdim1 : Module.finrank K (G.part 0) = 1 := by
    have h1ne : (1 : R) ≠ 0 := one_ne_zero
    have hli : LinearIndependent K (fun _ : Unit => (⟨1, by
        change H 0 1; simpa only [map_one] using G.scalar 1⟩ : G.part 0)) := by
      rw [linearIndependent_unique_iff]
      exact fun h => h1ne (congrArg Subtype.val h)
    have hsp : Submodule.span K (Set.range (fun _ : Unit => (⟨1, by
        change H 0 1; simpa only [map_one] using G.scalar 1⟩ : G.part 0))) = ⊤ := by
      ext ⟨x, hx⟩
      simp only [Submodule.mem_top, iff_true]
      obtain ⟨c, rfl⟩ := hc x hx
      refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun _ => c, ?_⟩
      apply Subtype.ext
      simp [Algebra.algebraMap_eq_smul_one]
    exact Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)
  have hpart0 := FB.part_finrank G 0
  rw [Nat.cast_zero, hdim1] at hpart0
  rw [numPoly_coeff]
  have he : {k : Key σ B // weight d w k = 0} ≃ {b : B // w b = 0} :=
    { toFun := fun ⟨⟨b, a⟩, h⟩ => ⟨b, by simp only [weight] at h; omega⟩
      invFun := fun ⟨b, h⟩ => ⟨(b, 0), by simp [weight, h]⟩
      left_inv := fun ⟨⟨b, a⟩, h⟩ => by
        simp only [weight] at h
        have hd0 : Finsupp.degree a = 0 := by
          have := FB.pos
          have hmul : d * Finsupp.degree a = 0 := by omega
          exact (mul_eq_zero.mp hmul).resolve_left (Nat.ne_of_gt this)
        have ha0 : a = 0 := by
          ext i
          have hle : a i ≤ Finsupp.degree a := Finsupp.le_degree i a
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        apply Subtype.ext
        exact Prod.ext rfl ha0.symm
      right_inv := fun _ => rfl }
  have hcard : Nat.card {b : B // w b = 0} = 1 := by
    rw [← Nat.card_congr he, ← hpart0]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  exact hcard

/-- **Core Hilbert Series Formula**: `(1 - t^d)^|σ| * hilbSeries G = ofPoly (numPolyZ w)`. -/
theorem hilbSeries_eq_numPoly_mul_geomPow [Fintype σ] [Fintype B]
    (FB : FreeBasis K H d w r g) (G : Grading (algebraMap K R) H) :
    hilbSeries G = ofPoly (numPolyZ w) * (geomSeries d) ^ Fintype.card σ := by
  classical
  apply Formal.ext
  intro q
  rw [hilbSeries_coeff, FB.part_finrank G q, coeff_mul_series_single]
  have hsum : ∑ x ∈ Finset.antidiagonal q,
      MvPowerSeries.coeff (Finsupp.single () x.1) (ofPoly (numPolyZ w)) *
        MvPowerSeries.coeff (Finsupp.single () x.2) ((geomSeries d) ^ Fintype.card σ) =
      ∑ x ∈ Finset.antidiagonal q,
        (((Finset.univ.filter (fun b : B => w b = x.1)).card *
          Nat.card {a : σ →₀ ℕ // d * Finsupp.degree a = x.2} : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ofPoly_coeff, numPolyZ_coeff, numPoly_coeff, geomPow_coeff d FB.pos x.2, Nat.cast_mul]
  rw [hsum, ← Nat.cast_sum]
  congr 1
  let P (x : ℕ × ℕ) := {b : B // w b = x.1} × {a : σ →₀ ℕ // d * Finsupp.degree a = x.2}
  have hfinA : ∀ n : ℕ, Finite {a : σ →₀ ℕ // d * Finsupp.degree a = n} := fun n => by
    refine Finite.of_injective (fun a : {a : σ →₀ ℕ // d * Finsupp.degree a = n} =>
      (fun i : σ => (⟨a.val i, by
        have hle := Finsupp.le_degree i a.val
        have := FB.pos
        nlinarith [a.property]⟩ : Fin (n + 1)))) ?_
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg (fun f : σ → Fin (n + 1) => (f i).val) hab
  have hfinP : ∀ x : ℕ × ℕ, Finite (P x) := fun x => by
    have := hfinA x.2; infer_instance
  let e : {k : Key σ B // weight d w k = q} ≃ Σ x : ↥(Finset.antidiagonal q), P x.val :=
    { toFun := fun ⟨⟨b, a⟩, h⟩ =>
        ⟨⟨(w b, d * Finsupp.degree a), Finset.mem_antidiagonal.mpr (by
          simp only [weight] at h; omega)⟩,
          (⟨b, rfl⟩, ⟨a, rfl⟩)⟩
      invFun := fun ⟨⟨⟨x1, x2⟩, hx⟩, (⟨b, hb⟩, ⟨a, ha⟩)⟩ =>
        ⟨(b, a), by
          simp only [weight]
          rw [hb, ha, add_comm]
          exact Finset.mem_antidiagonal.mp hx⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨x1, x2⟩, hx⟩, (⟨b, hb⟩, ⟨a, ha⟩)⟩ => by
        dsimp only at hb ha
        subst hb
        subst ha
        rfl }
  rw [Nat.card_congr e]
  let (n : ℕ) : Fintype {a : σ →₀ ℕ // d * Finsupp.degree a = n} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [Finset.sum_coe_sort (s := Finset.antidiagonal q) (f := fun x => Fintype.card (P x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change Fintype.card ({b : B // w b = x.1} × {a : σ →₀ ℕ // d * Finsupp.degree a = x.2}) = _
  rw [Fintype.card_prod, Fintype.card_subtype, Nat.card_eq_fintype_card]

theorem hilbSeries_mul_denom [Fintype σ] [Fintype B]
    (FB : FreeBasis K H d w r g) (G : Grading (algebraMap K R) H) :
    (1 - seriesT ^ d) ^ Fintype.card σ * hilbSeries G = ofPoly (numPolyZ w) := by
  rw [FB.hilbSeries_eq_numPoly_mul_geomPow G, ← mul_assoc, mul_comm ((1 - seriesT ^ d) ^ _),
    mul_assoc, ← mul_pow, one_sub_pow_mul_geomSeries FB.pos, one_pow, mul_one]

/-- The `k`-th graded piece of the Artinian quotient `R ⧸ (r)`. -/
def quotPart [Fintype σ] (G : Grading (algebraMap K R) H) (r : σ → R) (k : ℤ) :
    Submodule K (R ⧸ generated r Finset.univ) :=
  (G.part k).map (Ideal.Quotient.mkₐ K (generated r Finset.univ)).toLinearMap

/-- Each coefficient `(numPoly w).coeff k` equals `dim_K (R ⧸ (r))_k`. -/
theorem numPoly_coeff_eq_quotient_finrank [Fintype σ] [Fintype B]
    (FB : FreeBasis K H d w r g) (G : Grading (algebraMap K R) H)
    (hi : Independent (algebraMap K R) r g)
    (hs : ∀ x, ∃ c : B → K, x - ∑ b, algebraMap K R (c b) * g b ∈ generated r Finset.univ)
    (k : ℕ) :
    (numPoly w).coeff k = Module.finrank K (quotPart G r (k : ℤ)) := by
  classical
  let I := generated r Finset.univ
  let mkQ : R →ₗ[K] R ⧸ I := (Ideal.Quotient.mkₐ K I).toLinearMap
  have hmem : ∀ b : {b : B // w b = k}, mkQ (g b.val) ∈ quotPart G r (k : ℤ) := fun b =>
    ⟨g b.val,
      Eq.mp (congrArg (fun n : ℕ => H (n : ℤ) (g b.val)) b.property) (FB.generator b.val), rfl⟩
  let v : {b : B // w b = k} → quotPart G r (k : ℤ) := fun b => ⟨mkQ (g b.val), hmem b⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hval : mkQ (∑ j : {b : B // w b = k}, algebraMap K R (c j) * g j.val) = 0 := by
      have h1 := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at h1
      rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Algebra.smul_def, map_smul]
    have hI : ∑ j : {b : B // w b = k}, algebraMap K R (c j) * g j.val ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp hval
    let c' : B → K := fun j => if hj : w j = k then c ⟨j, hj⟩ else 0
    have hsum_eq : ∑ j : B, algebraMap K R (c' j) * g j =
        ∑ j : {b : B // w b = k}, algebraMap K R (c j) * g j.val := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : B => w j = k)]
      have hrest : ∑ j ∈ Finset.univ.filter (fun j : B => ¬ w j = k),
          algebraMap K R (c' j) * g j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : ¬ w j = k := (Finset.mem_filter.mp hj).2
        simp [c', hne]
      rw [hrest, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter (fun j : B => w j = k))]
      let eSub : {b : B // w b = k} ≃ ↥(Finset.univ.filter (fun j : B => w j = k)) :=
        { toFun := fun ⟨b, hb⟩ => ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
          invFun := fun ⟨b, hb⟩ => ⟨b, (Finset.mem_filter.mp hb).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      symm
      refine Fintype.sum_equiv eSub _ _ fun ⟨j, hj⟩ => ?_
      simp [eSub, c', hj]
    have h0 := hi c' (hsum_eq.symm ▸ hI) b.val
    simpa [c', b.property] using h0
  have hsp : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, ⟨x, hx, rfl⟩⟩ _
    obtain ⟨c, hc⟩ := hs x
    have hproj := G.projection_mem FB.parameter hc (k : ℤ)
    rw [map_sub, G.fixed hx, map_sum] at hproj
    have hterm : ∀ b : B, G.proj (k : ℤ) (algebraMap K R (c b) * g b) =
        if w b = k then c b • g b else 0 := by
      intro b
      rw [← Algebra.smul_def, G.smul, G.on_pure (FB.generator b)]
      by_cases hb : w b = k
      · subst hb; simp
      · have hne : (k : ℤ) ≠ (w b : ℤ) := by omega
        rw [ite_eq_right hne, ite_eq_right hb, smul_zero]
    simp_rw [hterm] at hproj
    have hmk_eq : mkQ x = ∑ b : {b : B // w b = k}, c b.val • mkQ (g b.val) := by
      have h0 : mkQ (x - ∑ b : B, if w b = k then c b • g b else 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hproj
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, map_sum]
      have hfilt : ∑ b : B, mkQ (if w b = k then c b • g b else 0) =
          ∑ b ∈ Finset.univ.filter (fun j : B => w j = k), c b • mkQ (g b) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : w b = k
        · rw [ite_eq_left hb, ite_eq_left hb, map_smul]
        · rw [ite_eq_right hb, ite_eq_right hb, map_zero]
      rw [hfilt, ← Finset.sum_coe_sort]
      let eSub : {b : B // w b = k} ≃ ↥(Finset.univ.filter (fun j : B => w j = k)) :=
        { toFun := fun ⟨b, hb⟩ => ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
          invFun := fun ⟨b, hb⟩ => ⟨b, (Finset.mem_filter.mp hb).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      symm
      refine Fintype.sum_equiv eSub _ _ fun ⟨b, hb⟩ => ?_
      rfl
    have hsub : (⟨mkQ x, ⟨x, hx, rfl⟩⟩ : quotPart G r (k : ℤ)) =
        ∑ b : {b : B // w b = k}, c b.val • v b := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      exact hmk_eq
    rw [hsub]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge), numPoly_coeff,
    Fintype.card_subtype]

/-- `g : B → R` is a free module basis of `R` over `MvPolynomial σ K` (via `aeval r`). -/
def moduleBasis [Fintype σ] [Fintype B] (FB : FreeBasis K H d w r g) :
    letI : Algebra (MvPolynomial σ K) R := (aeval (R := K) r).toRingHom.toAlgebra
    Module.Basis B (MvPolynomial σ K) R := by
  classical
  letI : Algebra (MvPolynomial σ K) R := (aeval (R := K) r).toRingHom.toAlgebra
  have hsmul : ∀ (p : MvPolynomial σ K) (x : R), p • x = aeval r p * x := fun _ _ => rfl
  refine Module.Basis.mk (v := g) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro f hf b
    ext a
    have hsum : ∑ k ∈ (Finset.univ.biUnion fun j : B =>
        (f j).support.image fun m => (j, m)),
        (f k.1).coeff k.2 • word r g k = 0 := by
      have hrewrite : ∀ j : B, aeval r (f j) * g j =
          ∑ m ∈ (f j).support, (f j).coeff m • word r g (j, m) := by
        intro j
        conv_lhs => rw [(f j).as_sum]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [word_smul]
      rw [Finset.sum_biUnion]
      · simp_rw [Finset.sum_image (fun m₁ _ m₂ _ h => (Prod.mk.inj h).2)]
        simpa only [hsmul, hrewrite] using hf
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hk1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hk2
        exact hne (Prod.mk.inj h2).1.symm
    by_cases ha : a ∈ (f b).support
    · have hmem : (b, a) ∈ Finset.univ.biUnion fun j : B =>
          (f j).support.image fun m => (j, m) :=
        Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
      exact linearIndependent_iff'.mp FB.independent _ _ hsum (b, a) hmem
    · exact Finsupp.notMem_support_iff.mp ha
  · intro x _hx
    clear _hx
    have hx : x ∈ words K r g := FB.spanning ▸ Submodule.mem_top
    rw [words] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨b, a⟩, rfl⟩ := hy
      have : word r g (b, a) = (monomial a (1 : K) : MvPolynomial σ K) • g b := by
        rw [hsmul, word_smul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c y _ hy =>
      have : c • y = (C c : MvPolynomial σ K) • y := by
        rw [hsmul, aeval_C, Algebra.smul_def]
      rw [this]
      exact Submodule.smul_mem _ _ hy

end FreeBasis

end HilbertSeries

/-! ## Section 3: Palindromic Transfer, Exact Degree, and Artinian Gorenstein Quotient -/

section PalindromicTransfer

theorem natDegree_one_sub_X_pow {k : ℕ} (hk : 0 < k) :
    (1 - Polynomial.X ^ k : Polynomial ℤ).natDegree = k := by
  have h1 : (1 - Polynomial.X ^ k : Polynomial ℤ) = -(Polynomial.X ^ k) + 1 := by ring
  rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  · rw [Polynomial.natDegree_one, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
    exact hk

theorem one_sub_X_pow_ne_zero {k : ℕ} (hk : 0 < k) :
    (1 - Polynomial.X ^ k : Polynomial ℤ) ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_left rfl, Polynomial.coeff_X_pow,
    ite_eq_right (Nat.ne_of_gt hk).symm, sub_zero, Polynomial.coeff_zero] at this
  exact one_ne_zero this

theorem coeff_zero_one_sub_X_pow {k : ℕ} (hk : 0 < k) :
    (1 - Polynomial.X ^ k : Polynomial ℤ).coeff 0 = 1 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_left rfl, Polynomial.coeff_X_pow,
    ite_eq_right (Nat.ne_of_gt hk).symm, sub_zero]

theorem reverse_one_sub_X_pow {k : ℕ} (hk : 0 < k) :
    (1 - Polynomial.X ^ k : Polynomial ℤ).reverse = -(1 - Polynomial.X ^ k) := by
  ext n
  rw [Polynomial.coeff_reverse, natDegree_one_sub_X_pow hk,
    Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  by_cases hn : n ≤ k
  · rw [Polynomial.revAt_le hn, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    by_cases h0 : n = 0
    · subst h0
      rw [Nat.sub_zero, ite_eq_right (Nat.ne_of_gt hk), ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right (Nat.ne_of_gt hk).symm]
      ring
    · by_cases hnk : n = k
      · subst hnk
        rw [Nat.sub_self, ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt hk).symm,
          ite_eq_right h0, ite_eq_left rfl]
        ring
      · have h1 : k - n ≠ 0 := by omega
        have h2 : k - n ≠ k := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h0, ite_eq_right hnk]
        ring
  · have hrev : Polynomial.revAt k n = n := by
      dsimp [Polynomial.revAt]
      exact ite_eq_right hn
    rw [hrev, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ k)]
    ring

theorem reverse_pow_mul_self {p : Polynomial ℤ} (m : ℕ) :
    (p ^ m).reverse = p.reverse ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    ext n
    rw [Polynomial.coeff_reverse, Polynomial.natDegree_one, Polynomial.coeff_one]
    by_cases h0 : n = 0
    · subst h0; simp [Polynomial.revAt]
    · have hrev : Polynomial.revAt 0 n = n := by
        dsimp [Polynomial.revAt]
        exact ite_eq_right (by omega : ¬ n ≤ 0)
      rw [hrev, Polynomial.coeff_one, ite_eq_right h0]
  | succ m ih =>
    rw [pow_succ, pow_succ, Polynomial.reverse_mul_of_domain (f := p ^ m) (g := p), ih]

/-- **Palindromic & Exact-Degree Transfer across Systems of Parameters**:
If `h * (1 - X^{d₀})^m = h₀ * (1 - X^e)^m` in `ℤ[X]` with `h(0) = h₀(0) = 1`, `h₀`
palindromic of exact degree `N₀`, and `d₀ * m = a + N₀`, then `a ≤ e * m`,
`h` has exact degree `e * m - a`, `h` is palindromic (`h.reverse = h`), and
`h.coeff (e * m - a) = 1`. -/
theorem palindromic_transfer {h h₀ : Polynomial ℤ} {d₀ e m a N₀ : ℕ}
    (hd₀ : 0 < d₀) (he : 0 < e)
    (heq : h * (1 - Polynomial.X ^ d₀) ^ m = h₀ * (1 - Polynomial.X ^ e) ^ m)
    (hh0 : h.coeff 0 = 1) (hh₀0 : h₀.coeff 0 = 1)
    (hdeg₀ : h₀.natDegree = N₀) (hrev₀ : h₀.reverse = h₀)
    (hshift : d₀ * m = a + N₀) :
    a ≤ e * m ∧
    h.natDegree = e * m - a ∧
    h.coeff (e * m - a) = 1 ∧
    h.reverse = h ∧
    (∀ k ≤ e * m - a, h.coeff (e * m - a - k) = h.coeff k) := by
  have hne : h ≠ 0 := fun hz => by rw [hz, Polynomial.coeff_zero] at hh0; exact zero_ne_one hh0
  have hne₀ : h₀ ≠ 0 := fun hz => by rw [hz, Polynomial.coeff_zero] at hh₀0; exact zero_ne_one hh₀0
  have hd_ne : (1 - Polynomial.X ^ d₀ : Polynomial ℤ) ^ m ≠ 0 :=
    pow_ne_zero m (one_sub_X_pow_ne_zero hd₀)
  have he_ne : (1 - Polynomial.X ^ e : Polynomial ℤ) ^ m ≠ 0 :=
    pow_ne_zero m (one_sub_X_pow_ne_zero he)
  have hdeg_eq := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_mul hne hd_ne, Polynomial.natDegree_mul hne₀ he_ne,
    Polynomial.natDegree_pow, Polynomial.natDegree_pow,
    natDegree_one_sub_X_pow hd₀, natDegree_one_sub_X_pow he, hdeg₀,
    mul_comm m d₀, mul_comm m e] at hdeg_eq
  have ha_le : a ≤ e * m := by omega
  have hdeg_h : h.natDegree = e * m - a := by omega
  have hrev_eq := congrArg Polynomial.reverse heq
  rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain,
    reverse_pow_mul_self m, reverse_pow_mul_self m,
    reverse_one_sub_X_pow hd₀, reverse_one_sub_X_pow he, hrev₀,
    neg_pow (1 - Polynomial.X ^ d₀) m, neg_pow (1 - Polynomial.X ^ e) m] at hrev_eq
  have hcancel : h.reverse * (1 - Polynomial.X ^ d₀) ^ m =
      h * (1 - Polynomial.X ^ d₀) ^ m := by
    rw [mul_left_comm h.reverse, mul_left_comm h₀, ← heq] at hrev_eq
    exact mul_left_cancel₀ (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) hrev_eq
  have hrev_h : h.reverse = h := mul_right_cancel₀ hd_ne hcancel
  have hsym : ∀ k ≤ e * m - a, h.coeff (e * m - a - k) = h.coeff k := by
    intro k hk
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff k) hrev_h
    rw [Polynomial.coeff_reverse, hdeg_h, Polynomial.revAt_le hk] at hc
    exact hc
  have htop : h.coeff (e * m - a) = 1 := by
    simpa [hh0] using hsym 0 (Nat.zero_le _)
  exact ⟨ha_le, hdeg_h, htop, hrev_h, hsym⟩

/-- From any `PairingAt K r H N` on a graded ring, the Artinian quotient `R ⧸ (r)` carries
a perfect multiplication pairing `(R ⧸ (r))_q × (R ⧸ (r))_{N-q} → K` supported in degree `N`. -/
theorem perfect_pairing_of_pairingAt {σ K R : Type} [Field K] [CommRing R] [Algebra K R]
    [Fintype σ] {H : ℤ → R → Prop} {r : σ → R} {N : ℕ}
    (G : Grading (algebraMap K R) H) (hpair : PairingAt K r H N) :
    ∃ φ : (R ⧸ generated r Finset.univ) →ₗ[K] K,
      (∀ (q : ℤ) (x : R ⧸ generated r Finset.univ), q ≠ N → x ∈ FreeBasis.quotPart G r q → φ x = 0) ∧
      (∀ (q : ℕ) (x : R ⧸ generated r Finset.univ), x ∈ FreeBasis.quotPart G r q → x ≠ 0 →
        q ≤ N ∧ ∃ y ∈ FreeBasis.quotPart G r (N - q : ℕ), φ (x * y) ≠ 0) := by
  let I := generated r Finset.univ
  obtain ⟨f, hker, hdeg, hnd⟩ := hpair
  let φ : (R ⧸ I) →ₗ[K] K :=
    (I.restrictScalars K).liftQ f (fun x hx => hker x hx)
  refine ⟨φ, ?_, ?_⟩
  · rintro q x hq ⟨a, ha, rfl⟩
    exact hdeg q a hq ha
  · rintro q x ⟨a, ha, rfl⟩ hne
    have hnotI : a ∉ I := fun h => hne (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hex : ∃ b : R, f (a * b) ≠ 0 := by
      by_contra! hall
      exact hnotI (hnd a hall)
    obtain ⟨b, hb⟩ := hex
    obtain ⟨T, hT⟩ := G.decompose b
    have hsum : ∑ p ∈ T, f (a * G.proj p b) ≠ 0 := by
      rwa [← map_sum, ← Finset.mul_sum, hT]
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hp_nonneg : 0 ≤ p := by
      by_contra hlt
      push Not at hlt
      rw [G.positive hlt (G.homogeneous p b), mul_zero, map_zero] at hp
      exact hp rfl
    have hsum_eq : (q : ℤ) + p = (N : ℤ) := by
      by_contra hne'
      exact hp (hdeg _ _ hne' (G.multiply ha (G.homogeneous p b)))
    refine ⟨by omega, Ideal.Quotient.mk I (G.proj p b), ?_, hp⟩
    refine ⟨G.proj p b, ?_, rfl⟩
    have hp_eq : p = ((N - q : ℕ) : ℤ) := by omega
    rw [← hp_eq]
    exact G.homogeneous p b

/-- **Main Algebraic Hilbert Numerator Theorem**:
From any symmetric rescaled presentation `P₀` (scale `k > 0`, parameter degree `k * d₀`,
socle `k * N₀`, shift `d₀ * m = a + N₀`) and any homogeneous system of parameters `s`
of degree `e > 0`, establishes:
- `|σ| = m`, `s` is a regular sequence (`Chain s ∅`), `a ≤ e * m`,
- `PairingAt K s HR (e * m - a)` (Artinian Gorenstein quotient of socle degree `e * m - a`),
- `FreeBasis K HR e w s g`, `(1 - t^e)^m * hilbSeries L = ofPoly (numPolyZ w)`,
- `(numPoly w).coeff j = dim_K (R ⧸ (s))_j`, exact degree `e * m - a`,
  `h(0) = h(e * m - a) = 1`, palindromicity `h.reverse = h`. -/
theorem poincare_of_rescaled_presentation
    {σ₀ B₀ σ K R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing R] [Algebra K R] [IsDomain R]
    [Fintype σ₀] [Fintype B₀] [Fintype σ] [DecidableEq σ]
    {HR : ℤ → R → Prop} (L : Grading (algebraMap K R) HR) (hc : Connected K HR)
    {k d₀ N₀ a e : ℕ} (hk : 0 < k) (hd₀ : 0 < d₀)
    {w₀ : B₀ → ℕ} {r₀ : σ₀ → R} {g₀ : B₀ → R}
    (P₀ : Presentation K (rescalePart HR k) (k * d₀) (fun b => k * w₀ b) r₀ g₀)
    (hτ₀ : ∃ τ₀ : B₀ ≃ B₀, ∀ j, w₀ j + w₀ (τ₀ j) = N₀)
    (hshift : d₀ * Fintype.card σ₀ = a + N₀)
    {s : σ → R} (hs : System K HR e s) :
    Fintype.card σ = Fintype.card σ₀ ∧
    Regular.Chain s ∅ ∧
    a ≤ e * Fintype.card σ ∧
    PairingAt K s HR (e * Fintype.card σ - a) ∧
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R),
      FreeBasis K HR e w s g ∧
      (1 - seriesT ^ e) ^ Fintype.card σ * hilbSeries L = ofPoly (numPolyZ w) ∧
      (∀ j, (numPoly w).coeff j = Module.finrank K (FreeBasis.quotPart L s (j : ℤ))) ∧
      (numPoly w).natDegree = e * Fintype.card σ - a ∧
      (numPoly w).coeff 0 = 1 ∧
      (numPoly w).coeff (e * Fintype.card σ - a) = 1 ∧
      (numPoly w).reverse = numPoly w ∧
      (∀ j ≤ e * Fintype.card σ - a,
        (numPoly w).coeff (e * Fintype.card σ - a - j) = (numPoly w).coeff j) := by
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hFB₀ : FreeBasis K HR d₀ w₀ r₀ g₀ := by
    refine ⟨hd₀, ?_, ?_, P₀.independent, P₀.spanning⟩
    · intro i
      have hp := P₀.parameter i
      unfold rescalePart at hp
      rw [Nat.cast_mul, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hk0] at hp
      exact hp
    · intro b
      have hg := P₀.generator b
      unfold rescalePart at hg
      rw [Nat.cast_mul, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hk0] at hg
      exact hg
  obtain ⟨b₀_zero, hb₀_zero⟩ := hFB₀.zero_shift L
  obtain ⟨τ₀, hτ₀_spec⟩ := hτ₀
  have hsym_k : Symmetric (fun b => k * w₀ b) := by
    refine ⟨τ₀ b₀_zero, τ₀, fun j => ?_⟩
    dsimp only
    have h1 := hτ₀_spec j
    have h2 := hτ₀_spec b₀_zero
    rw [hb₀_zero, zero_add] at h2
    rw [← mul_add, h1, h2]
  have hproj0 : ∀ i, L.proj 0 (r₀ i) = 0 := fun i => by
    rw [L.on_pure (hFB₀.parameter i), ite_eq_right (by omega)]
  have hres := P₀.change_grading (rescaleGrading L k hk) L hsym_k hc hproj0
  obtain ⟨hchain, N, hpair⟩ := hres e σ s hs
  have hcard : Fintype.card σ = Fintype.card σ₀ := by
    have hdim := (P₀.dimension (τ₀ b₀_zero)).symm.trans hs.dimension
    rw [Nat.card_eq_fintype_card] at hdim
    exact_mod_cast hdim.symm
  let := hs.finite_residue
  obtain ⟨B, hB, w, g, FB, hi, hspan, hw_le, hτ⟩ :=
    freeBasis_of_pairingAt L hs.pos hs.degree hchain hpair
  have hEq₀ := hFB₀.hilbSeries_mul_denom L
  have hEq₁ := FB.hilbSeries_mul_denom L
  rw [← hcard] at hEq₀
  have hser : ofPoly (numPolyZ w * (1 - Polynomial.X ^ d₀) ^ Fintype.card σ) =
      ofPoly (numPolyZ w₀ * (1 - Polynomial.X ^ e) ^ Fintype.card σ) := by
    rw [ofPoly_mul, ofPoly_mul, ofPoly_pow, ofPoly_pow, ofPoly_sub, ofPoly_sub,
      ofPoly_one, ofPoly_X_pow, ofPoly_X_pow, ← hEq₀, ← hEq₁]
    ring
  have hpoly := ofPoly_injective hser
  have h₀_props := numPoly_natDegree_eq_of_involution ⟨b₀_zero, hb₀_zero⟩ ⟨τ₀, hτ₀_spec⟩
  have h₀_c0 : (numPoly w₀).coeff 0 = 1 := hFB₀.coeff_zero_eq_one_of_connected L hc
  have h_c0 : (numPoly w).coeff 0 = 1 := FB.coeff_zero_eq_one_of_connected L hc
  have h₀Z_c0 : (numPolyZ w₀).coeff 0 = 1 := by rw [numPolyZ_coeff, h₀_c0]; rfl
  have hZ_c0 : (numPolyZ w).coeff 0 = 1 := by rw [numPolyZ_coeff, h_c0]; rfl
  have h₀Z_deg : (numPolyZ w₀).natDegree = N₀ := by
    rw [numPolyZ, Polynomial.natDegree_map_eq_of_injective Nat.cast_injective, h₀_props.1]
  have h₀Z_rev : (numPolyZ w₀).reverse = numPolyZ w₀ := by
    ext j
    rw [Polynomial.coeff_reverse, h₀Z_deg, numPolyZ_coeff]
    by_cases hj : j ≤ N₀
    · rw [Polynomial.revAt_le hj, numPolyZ_coeff, h₀_props.2.2.1 j hj]
    · have hrev : Polynomial.revAt N₀ j = j := by
        dsimp [Polynomial.revAt]
        exact ite_eq_right hj
      rw [hrev, numPolyZ_coeff]
  have hshift' : d₀ * Fintype.card σ = a + N₀ := hcard.symm ▸ hshift
  obtain ⟨ha_le, hZ_deg, _, _, _⟩ :=
    palindromic_transfer hd₀ hs.pos hpoly hZ_c0 h₀Z_c0 h₀Z_deg h₀Z_rev hshift'
  have h_props := numPoly_natDegree_eq_of_involution (FB.zero_shift L) hτ
  have hN_eq : N = e * Fintype.card σ - a := by
    have h1 : (numPolyZ w).natDegree = (numPoly w).natDegree := by
      rw [numPolyZ, Polynomial.natDegree_map_eq_of_injective Nat.cast_injective]
    omega
  subst hN_eq
  refine ⟨hcard, hchain, ha_le, hpair, B, hB, w, g, FB, hEq₁,
    fun j => FB.numPoly_coeff_eq_quotient_finrank L hi hspan j,
    h_props.1, h_c0, ?_, h_props.2.2.2, h_props.2.2.1⟩
  rw [h_props.2.1, h_c0]

end PalindromicTransfer

/-! ## Section 4: Standard-Graded Cones, Squares, Cone Degree, and Evaluation at 1 -/

section ConeDegreeAndEvalOne

/-- A standard-graded `K`-algebra `S` (connected, generated in degree `1`). -/
structure StandardGraded (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S]
    {HS : ℤ → S → Prop} (GS : Grading (algebraMap K S) HS) : Prop where
  connected : Connected K HS
  gen_deg_one : ∃ (ι : Type) (_ : Fintype ι) (v : ι → S),
    (∀ i, HS 1 (v i)) ∧ Function.Surjective (aeval (R := K) v)

/-- Helper avoiding `Algebra A A` module diamonds when proving `f.Finite`. -/
private theorem ringHom_finite_of_finset_span {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (T : Finset B)
    (h : ∀ b : B, ∃ c : T → A, b = ∑ t : T, f (c t) * t.val) :
    f.Finite := by
  let : Algebra A B := f.toAlgebra
  rw [RingHom.Finite, Module.finite_def]
  refine ⟨T, eq_top_iff.mpr fun b _ => ?_⟩
  obtain ⟨c, rfl⟩ := h b
  exact Submodule.sum_mem _ fun t _ =>
    Submodule.smul_mem _ (c t) (Submodule.subset_span t.property)

/-- Degree-2 homogeneous system of parameters `x_i = ℓ_i^2` on an intermediate graded ring
`S² ⊆ R ⊆ S` (`\eqref{eq:orbit}`), built from linear Noether normalization of `S`. -/
theorem exists_square_system_of_orbit_sandwich
    {K S R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing S] [Algebra K S] [IsDomain S] [Algebra.FiniteType K S]
    [CommRing R] [Algebra K R]
    {HS : ℤ → S → Prop} {HR : ℤ → R → Prop}
    (GS : Grading (algebraMap K S) HS)
    (hStd : StandardGraded K GS)
    (ι : R →ₐ[K] S) (hι_inj : Function.Injective ι)
    (hι_graded : ∀ q x, HR q x ↔ HS q (ι x))
    (hsq_mem : ∀ s : S, ∃ a : R, ι a = s ^ 2) :
    ∃ (σ : Type) (_ : Fintype σ) (ℓ : σ → S) (x : σ → R),
      Normalize.Normalized (GS.part 1) ℓ ∧
      (∀ i, ι (x i) = (ℓ i) ^ 2) ∧
      System K HR 2 x := by
  classical
  obtain ⟨ι₀, hι₀, v, hv, hsurj⟩ := hStd.gen_deg_one
  obtain ⟨σ, hσ, ℓ, hℓ_mem, hℓ_inj, hℓ_fin⟩ :=
    Normalize.normalize v (GS.part 1) hv hsurj
  choose x hx using fun i : σ => hsq_mem (ℓ i)
  have hx_deg : ∀ i, HR 2 (x i) := fun i => by
    rw [hι_graded, hx i, sq]
    exact GS.multiply (hℓ_mem i) (hℓ_mem i)
  have hcomp : ι.comp (aeval (R := K) x) = aeval (R := K) (fun i => (ℓ i) ^ 2) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hx i]
  have hx_inj : Function.Injective (aeval (R := K) x) := by
    intro p q hpq
    have h1 : aeval (R := K) (fun i => (ℓ i) ^ 2) p = aeval (R := K) (fun i => (ℓ i) ^ 2) q := by
      have := congrArg ι hpq
      simpa only [← AlgHom.comp_apply, hcomp] using this
    let sqEnd : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
      MvPolynomial.aeval (fun i => (MvPolynomial.X i : MvPolynomial σ K) ^ 2)
    have hsq_comp : (aeval (R := K) ℓ).comp sqEnd = aeval (R := K) (fun i => (ℓ i) ^ 2) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [sqEnd]
    have h2 : sqEnd p = sqEnd q := hℓ_inj (by
      simpa only [← AlgHom.comp_apply, hsq_comp] using h1)
    ext m
    have hcoeff : ∀ f : MvPolynomial σ K, (sqEnd f).coeff (2 • m) = f.coeff m := by
      intro f
      conv_lhs => rw [f.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ n ∈ f.support,
          (sqEnd (MvPolynomial.monomial n (f.coeff n))).coeff (2 • m) =
            if n = m then f.coeff m else 0 := by
        intro n _
        have hmon : sqEnd (MvPolynomial.monomial n (f.coeff n)) =
            MvPolynomial.monomial (2 • n) (f.coeff n) := by
          rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap]
          congr 1
          rw [Finsupp.prod, Finsupp.prod]
          have hsupp : (2 • n).support = n.support := by
            ext i
            simp only [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul]
            omega
          rw [hsupp]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finsupp.smul_apply, smul_eq_mul, pow_mul]
        rw [hmon, MvPolynomial.coeff_monomial]
        by_cases hnm : n = m
        · subst hnm; simp
        · have h2ne : 2 • n ≠ 2 • m := fun heq => hnm (by
            ext i
            have := Finsupp.ext_iff.mp heq i
            simp only [Finsupp.smul_apply, smul_eq_mul] at this
            omega)
          rw [ite_eq_right h2ne, ite_eq_right hnm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hm : m ∈ f.support
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm]
    rw [← hcoeff p, ← hcoeff q, h2]
  have hx_fin : (aeval (R := K) x).toRingHom.Finite := by
    let sqEnd : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
      MvPolynomial.aeval (fun i => (MvPolynomial.X i : MvPolynomial σ K) ^ 2)
    have hsq_fin : sqEnd.toRingHom.Finite := by
      let genSet : Finset (MvPolynomial σ K) :=
        (Finset.powerset (Finset.univ : Finset σ)).image
          (fun T : Finset σ => ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial σ K))
      refine ringHom_finite_of_finset_span sqEnd.toRingHom genSet fun p => ?_
      have hTprod : ∀ T : Finset σ, (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial σ K)) =
          MvPolynomial.monomial (T.sum fun i => Finsupp.single i 1) 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      have hsqq : ∀ (q : σ →₀ ℕ) (c : K), sqEnd (MvPolynomial.monomial q c) =
          MvPolynomial.monomial (2 • q) c := by
        intro q c
        rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap]
        congr 1
        rw [Finsupp.prod, Finsupp.prod]
        have hsupp : (2 • q).support = q.support := by
          ext i
          simp only [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul]
          omega
        rw [hsupp]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul, pow_mul]
      let parOf (m : σ →₀ ℕ) : Finset σ := m.support.filter (fun i => m i % 2 = 1)
      let halfOf (m : σ →₀ ℕ) : σ →₀ ℕ := m.mapRange (fun n => n / 2) (by simp)
      have hmon_decomp : ∀ m : σ →₀ ℕ,
          MvPolynomial.monomial m (p.coeff m) =
            sqEnd (MvPolynomial.monomial (halfOf m) (p.coeff m)) *
              ∏ i ∈ parOf m, (MvPolynomial.X i : MvPolynomial σ K) := by
        intro m
        rw [hsqq, hTprod, MvPolynomial.monomial_mul_monomial, mul_one]
        have hmeq : m = 2 • halfOf m + ∑ i ∈ parOf m, Finsupp.single i 1 := by
          ext i
          rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finsupp_finset_sum_apply]
          simp only [halfOf, Finsupp.mapRange_apply, Finsupp.single_apply]
          rw [Finset.sum_ite_eq']
          by_cases hiT : i ∈ parOf m
          · rw [ite_eq_left hiT]
            have hmod : m i % 2 = 1 := (Finset.mem_filter.mp hiT).2
            omega
          · rw [ite_eq_right hiT]
            have hmod : m i % 2 = 0 := by
              by_cases h0 : m i = 0
              · omega
              · have hmem : i ∈ m.support := Finsupp.mem_support_iff.mpr h0
                have hne : m i % 2 ≠ 1 := fun h => hiT (Finset.mem_filter.mpr ⟨hmem, h⟩)
                omega
            omega
        rw [← hmeq]
      refine ⟨fun t => ∑ m ∈ p.support.filter (fun m =>
          (∏ i ∈ parOf m, (MvPolynomial.X i : MvPolynomial σ K)) = t.val),
          MvPolynomial.monomial (halfOf m) (p.coeff m), ?_⟩
      conv_lhs => rw [p.as_sum]
      have hfib : ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) =
          ∑ t ∈ genSet, ∑ m ∈ p.support.filter (fun m =>
            (∏ i ∈ parOf m, (MvPolynomial.X i : MvPolynomial σ K)) = t),
            MvPolynomial.monomial m (p.coeff m) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun m _ =>
          Finset.mem_image.mpr ⟨parOf m, Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩) _
      rw [hfib, ← Finset.sum_coe_sort genSet]
      refine Finset.sum_congr rfl fun t _ => ?_
      change _ = sqEnd _ * t.val
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmt := (Finset.mem_filter.mp hm).2
      rw [← hmt]
      exact hmon_decomp m
    have hS_fin : (aeval (R := K) (fun i => (ℓ i) ^ 2)).toRingHom.Finite := by
      have hsq_comp : (aeval (R := K) ℓ).toRingHom.comp sqEnd.toRingHom =
          (aeval (R := K) (fun i => (ℓ i) ^ 2)).toRingHom := by
        ext i <;> simp [sqEnd]
      rw [← hsq_comp]
      exact hℓ_fin.comp hsq_fin
    let algR : Algebra (MvPolynomial σ K) R := (aeval (R := K) x).toRingHom.toAlgebra
    let algS : Algebra (MvPolynomial σ K) S :=
      (aeval (R := K) (fun i => (ℓ i) ^ 2)).toRingHom.toAlgebra
    have hmodS : Module.Finite (MvPolynomial σ K) S :=
      RingHom.finite_algebraMap.mp hS_fin
    let fLin : R →ₗ[MvPolynomial σ K] S :=
      { toFun := ι
        map_add' := map_add ι
        map_smul' := fun p r => by
          change ι (aeval x p * r) = aeval (fun i => (ℓ i) ^ 2) p * ι r
          rw [map_mul, ← AlgHom.comp_apply, hcomp] }
    have hmodR : Module.Finite (MvPolynomial σ K) R := by
      let : IsNoetherian (MvPolynomial σ K) S := isNoetherian_of_isNoetherianRing_of_finite _ _
      exact Module.Finite.of_injective fLin hι_inj
    exact RingHom.finite_algebraMap.mpr hmodR
  exact ⟨σ, hσ, ℓ, x, ⟨hℓ_mem, hℓ_inj, hℓ_fin⟩, hx, ⟨by decide, hx_deg, hx_inj, hx_fin⟩⟩

/-- **Rational ε-N limit of binomial ratios**: for `m > 0` and integer shift `s : ℤ` (`s ≥ 0`),
`C(n - s + m - 1, m - 1) / C(n + m - 1, m - 1) → 1` as `n → ∞`. -/
theorem choose_shift_ratio_limit (m s : ℕ) (hm : 0 < m) :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |((if s ≤ n then Nat.choose (n - s + (m - 1)) (m - 1) else 0 : ℕ) : ℚ) /
        (Nat.choose (n + (m - 1)) (m - 1) : ℚ) - 1| < ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simp only [Nat.succ_sub_one]
  induction k with
  | zero =>
    intro ε hε
    refine ⟨s, fun n hn => ?_⟩
    simp [hn, hε]
  | succ k ih =>
    intro ε hε
    -- Use `C(n - s + k + 1, k + 1) / C(n + k + 1, k + 1) = ((n - s + k + 1)/(n + k + 1)) * (prev ratio)`.
    have hprev_le : ∀ n ≥ s,
        ((Nat.choose (n - s + k) k : ℚ) / (Nat.choose (n + k) k : ℚ)) ≤ 1 := fun n hn => by
      have hpos : (0 : ℚ) < (Nat.choose (n + k) k : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega : k ≤ n + k)
      rw [div_le_one hpos]
      exact_mod_cast Nat.choose_le_choose k (by omega : n - s + k ≤ n + k)
    have hprev_nn : ∀ n ≥ s,
        0 ≤ ((Nat.choose (n - s + k) k : ℚ) / (Nat.choose (n + k) k : ℚ)) := fun n _ => by
      positivity
    obtain ⟨N₁, hN₁⟩ := ih (Nat.succ_pos k) (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 * (s : ℚ)) / ε)
    refine ⟨max s (max N₁ N₂), fun n hn => ?_⟩
    have hsn : s ≤ n := le_trans (le_max_left _ _) hn
    have hN₁n : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hN₂n : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    rw [ite_eq_left hsn]
    have hstep :
        (Nat.choose (n - s + (k + 1)) (k + 1) : ℚ) / (Nat.choose (n + (k + 1)) (k + 1) : ℚ) =
        (((n - s + (k + 1) : ℕ) : ℚ) / ((n + (k + 1) : ℕ) : ℚ)) *
          ((Nat.choose (n - s + k) k : ℚ) / (Nat.choose (n + k) k : ℚ)) := by
      have h1 : ((k + 1 : ℕ) : ℚ) * (Nat.choose (n - s + (k + 1)) (k + 1) : ℚ) =
          ((n - s + (k + 1) : ℕ) : ℚ) * (Nat.choose (n - s + k) k : ℚ) := by
        have hnat := add_one_mul_choose_eq (n - s + k) k
        rw [Nat.add_assoc] at hnat
        have : (k + 1) * Nat.choose (n - s + (k + 1)) (k + 1) =
            (n - s + (k + 1)) * Nat.choose (n - s + k) k := by
          linarith
        exact_mod_cast this
      have h2 : ((k + 1 : ℕ) : ℚ) * (Nat.choose (n + (k + 1)) (k + 1) : ℚ) =
          ((n + (k + 1) : ℕ) : ℚ) * (Nat.choose (n + k) k : ℚ) := by
        have hnat := add_one_mul_choose_eq (n + k) k
        rw [Nat.add_assoc] at hnat
        have : (k + 1) * Nat.choose (n + (k + 1)) (k + 1) =
            (n + (k + 1)) * Nat.choose (n + k) k := by
          linarith
        exact_mod_cast this
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hd1 : (Nat.choose (n + (k + 1)) (k + 1) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
      have hd2 : (Nat.choose (n + k) k : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
      have hd3 : ((n + (k + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hd1, hd2, hd3]
      have h3 : ((k + 1 : ℕ) : ℚ) * ((Nat.choose (n - s + (k + 1)) (k + 1) : ℚ) *
          ((n + (k + 1) : ℕ) : ℚ) * (Nat.choose (n + k) k : ℚ)) =
          ((k + 1 : ℕ) : ℚ) * ((Nat.choose (n + (k + 1)) (k + 1) : ℚ) *
          ((n - s + (k + 1) : ℕ) : ℚ) * (Nat.choose (n - s + k) k : ℚ)) := by
        calc ((k + 1 : ℕ) : ℚ) * ((Nat.choose (n - s + (k + 1)) (k + 1) : ℚ) *
              ((n + (k + 1) : ℕ) : ℚ) * (Nat.choose (n + k) k : ℚ))
            = (((k + 1 : ℕ) : ℚ) * (Nat.choose (n - s + (k + 1)) (k + 1) : ℚ)) *
                (((n + (k + 1) : ℕ) : ℚ) * (Nat.choose (n + k) k : ℚ)) := by ring
          _ = (((n - s + (k + 1) : ℕ) : ℚ) * (Nat.choose (n - s + k) k : ℚ)) *
                (((k + 1 : ℕ) : ℚ) * (Nat.choose (n + (k + 1)) (k + 1) : ℚ)) := by rw [h1, ← h2]
          _ = ((k + 1 : ℕ) : ℚ) * ((Nat.choose (n + (k + 1)) (k + 1) : ℚ) *
                ((n - s + (k + 1) : ℕ) : ℚ) * (Nat.choose (n - s + k) k : ℚ)) := by ring
      exact mul_left_cancel₀ hk1 h3
    rw [hstep]
    set a : ℚ := ((n - s + (k + 1) : ℕ) : ℚ) / ((n + (k + 1) : ℕ) : ℚ)
    set b : ℚ := (Nat.choose (n - s + k) k : ℚ) / (Nat.choose (n + k) k : ℚ)
    have hb_bd : |b - 1| < ε / 2 := by
      have := hN₁ n hN₁n
      rwa [ite_eq_left hsn] at this
    have ha_bd : |a - 1| < ε / 2 := by
      have hden : (0 : ℚ) < ((n + (k + 1) : ℕ) : ℚ) := by positivity
      have hcast : ((n - s + (k + 1) : ℕ) : ℚ) + (s : ℚ) = ((n + (k + 1) : ℕ) : ℚ) := by
        exact_mod_cast (by omega : n - s + (k + 1) + s = n + (k + 1))
      have ha_diff : a - 1 = -(s : ℚ) / ((n + (k + 1) : ℕ) : ℚ) := by
        dsimp only [a]
        field_simp [ne_of_gt hden]
        linarith
      rw [ha_diff, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg s), abs_of_pos hden,
        div_lt_iff₀ hden]
      have h2s : 2 * (s : ℚ) < (N₂ : ℚ) * ε := (div_lt_iff₀ hε).mp hN₂
      have hN2le : (N₂ : ℚ) ≤ ((n + (k + 1) : ℕ) : ℚ) := by
        exact_mod_cast (by omega : N₂ ≤ n + (k + 1))
      nlinarith
    have hb_le1 : |b| ≤ 1 := abs_le.mpr ⟨by linarith [hprev_nn n hsn], hprev_le n hsn⟩
    have htri : |a * b - 1| ≤ |a - 1| * |b| + |b - 1| := by
      calc |a * b - 1| = |(a - 1) * b + (b - 1)| := by ring_nf
        _ ≤ |(a - 1) * b| + |b - 1| := abs_add_le _ _
        _ = |a - 1| * |b| + |b - 1| := by rw [abs_mul]
    have hmul : |a - 1| * |b| ≤ |a - 1| := by
      nlinarith [abs_nonneg (a - 1)]
    linarith

/-- Forward shift version: `C(n + s + m - 1, m - 1) / C(n + m - 1, m - 1) → 1` as `n → ∞`. -/
theorem choose_add_ratio_limit (m s : ℕ) (hm : 0 < m) :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(Nat.choose (n + s + (m - 1)) (m - 1) : ℚ) /
        (Nat.choose (n + (m - 1)) (m - 1) : ℚ) - 1| < ε := by
  intro ε hε
  -- Note `r(n) = C(n+s+m-1, m-1) / C(n+m-1, m-1) = 1 / (C((n+s)-s+m-1, m-1) / C((n+s)+m-1, m-1))`.
  have hε' : 0 < min (1 / 2 : ℚ) (ε / 2) := lt_min (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := choose_shift_ratio_limit m s hm (min (1 / 2) (ε / 2)) hε'
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN (n + s) (by omega)
  rw [ite_eq_left (by omega : s ≤ n + s), Nat.add_sub_cancel] at h1
  set u : ℚ := (Nat.choose (n + (m - 1)) (m - 1) : ℚ) / (Nat.choose (n + s + (m - 1)) (m - 1) : ℚ)
  have hu_pos : 0 < u := by
    dsimp only [u]
    have h1' : (0 : ℚ) < (Nat.choose (n + (m - 1)) (m - 1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h2' : (0 : ℚ) < (Nat.choose (n + s + (m - 1)) (m - 1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    exact div_pos h1' h2'
  have hu_close : |u - 1| < min (1 / 2) (ε / 2) := h1
  have hu_ge : (1 / 2 : ℚ) < u := by
    have := (abs_lt.mp (lt_of_lt_of_le hu_close (min_le_left _ _))).1
    linarith
  have hu_lt : |u - 1| < ε / 2 := lt_of_lt_of_le hu_close (min_le_right _ _)
  have hinv : (Nat.choose (n + s + (m - 1)) (m - 1) : ℚ) /
      (Nat.choose (n + (m - 1)) (m - 1) : ℚ) = u⁻¹ := by
    dsimp only [u]; rw [inv_div]
  rw [hinv]
  have hdiff : u⁻¹ - 1 = -(u - 1) / u := by
    field_simp [ne_of_gt hu_pos]
    ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos hu_pos, div_lt_iff₀ hu_pos]
  nlinarith

/-- **Projective / Cone Degree Predicate**: `HasConeDegree GS m d` asserts that the
standard-graded domain `S` of Krull dimension `m` has Hilbert-polynomial projective degree `d`:
- for `m = 0`: `d = 1` (reduced point `{0}`),
- for `m ≥ 1`: `dim_K S_n / C(n + m - 1, m - 1) → d` as `n → ∞` (in `ℚ`). -/
def HasConeDegree {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {HS : ℤ → S → Prop} (GS : Grading (algebraMap K S) HS) (m d : ℕ) : Prop :=
  if m = 0 then d = 1
  else ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    |(Module.finrank K (GS.part (n : ℤ)) : ℚ) /
      (Nat.choose (n + (m - 1)) (m - 1) : ℚ) - (d : ℚ)| < ε

theorem HasConeDegree.unique {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {HS : ℤ → S → Prop} {GS : Grading (algebraMap K S) HS} {m d₁ d₂ : ℕ}
    (h₁ : HasConeDegree GS m d₁) (h₂ : HasConeDegree GS m d₂) : d₁ = d₂ := by
  unfold HasConeDegree at h₁ h₂
  split_ifs at h₁ h₂
  · exact h₁.trans h₂.symm
  · obtain ⟨N₁, hN₁⟩ := h₁ (1 / 2) (by norm_num)
    obtain ⟨N₂, hN₂⟩ := h₂ (1 / 2) (by norm_num)
    have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
    have hdiff : |(d₁ : ℚ) - (d₂ : ℚ)| < 1 := by
      set q : ℚ := (Module.finrank K (GS.part ((max N₁ N₂ : ℕ) : ℤ)) : ℚ) /
        (Nat.choose (max N₁ N₂ + (m - 1)) (m - 1) : ℚ)
      calc |(d₁ : ℚ) - (d₂ : ℚ)| = |(q - (d₂ : ℚ)) - (q - (d₁ : ℚ))| := by ring_nf
        _ ≤ |q - (d₂ : ℚ)| + |q - (d₁ : ℚ)| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
        _ = 1 := by norm_num
    have hint : |(d₁ : ℤ) - (d₂ : ℤ)| < 1 := by exact_mod_cast hdiff
    have heq : (d₁ : ℤ) = (d₂ : ℤ) := by
      have := abs_lt.mp hint
      omega
    exact_mod_cast heq

/-- Helper: induced field map `FractionRing A →+* FractionRing B` from an injective ring hom
between integral domains. -/
def fracMap {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (f : A →+* B) (hf : Function.Injective f) : FractionRing A →+* FractionRing B :=
  IsLocalization.map (FractionRing B) f (M := nonZeroDivisors A) (T := nonZeroDivisors B)
    (fun x hx => mem_nonZeroDivisors_of_ne_zero (fun hz =>
      nonZeroDivisors.ne_zero hx (hf (by rwa [map_zero]))))

theorem fracMap_algebraMap {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (f : A →+* B) (hf : Function.Injective f) (a : A) :
    fracMap f hf (algebraMap A (FractionRing A) a) = algebraMap B (FractionRing B) (f a) :=
  IsLocalization.map_eq _ a

/-- Helper: `FractionRing S` is spanned over `FractionRing P` by any `P`-spanning family of `S`
when `S` is finite (hence integral) over `P`. -/
theorem frac_span_of_finite {P S : Type} [CommRing P] [IsDomain P] [CommRing S] [IsDomain S]
    (f : P →+* S) (hf : Function.Injective f) (hfin : f.Finite)
    {ι : Type} {u : ι → S}
    (hspan : letI : Algebra P S := f.toAlgebra
      Submodule.span P (Set.range u) = ⊤) :
    letI : Algebra (FractionRing P) (FractionRing S) := (fracMap f hf).toAlgebra
    Submodule.span (FractionRing P)
      (Set.range (fun i => algebraMap S (FractionRing S) (u i))) = ⊤ := by
  let algPS : Algebra P S := f.toAlgebra
  let algFPFS : Algebra (FractionRing P) (FractionRing S) := (fracMap f hf).toAlgebra
  have hsmul : ∀ (a : P) (s : S),
      algebraMap P (FractionRing P) a • algebraMap S (FractionRing S) s =
        algebraMap S (FractionRing S) (a • s) := fun a s => by
    change fracMap f hf (algebraMap P (FractionRing P) a) * algebraMap S (FractionRing S) s =
      algebraMap S (FractionRing S) (f a * s)
    rw [fracMap_algebraMap, map_mul]
  have hS_in : ∀ s : S, algebraMap S (FractionRing S) s ∈
      Submodule.span (FractionRing P) (Set.range (fun i => algebraMap S (FractionRing S) (u i))) := by
    intro s
    have hs : s ∈ Submodule.span P (Set.range u) := hspan ▸ Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [← hsmul]
      exact Submodule.smul_mem _ _ hx
  have : Module.Finite P S := RingHom.finite_algebraMap.mp hfin
  have : Algebra.IsIntegral P S := Algebra.IsIntegral.of_finite P S
  rw [eq_top_iff]
  intro z _
  obtain ⟨s, t, ht_mem, rfl⟩ := IsFractionRing.div_surjective (A := S) z
  have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht_mem
  -- Since `t` is integral over `P`, take minimal-degree nonzero polynomial over `P` killing `t`
  -- to get `p ∈ P \ {0}` with `f p = t * q` for some `q ∈ S`!
  have hint : IsIntegral P t := Algebra.IsIntegral.isIntegral t
  have hex : ∃ (p : P) (q : S), p ≠ 0 ∧ f p = t * q := by
    obtain ⟨g, hg_mon, hg_eval⟩ := hint
    suffices ∀ (n : ℕ) (g : Polynomial P), g.natDegree ≤ n → g ≠ 0 →
        Polynomial.aeval t g = 0 → ∃ (p : P) (q : S), p ≠ 0 ∧ f p = t * q from
      this g.natDegree g le_rfl hg_mon.ne_zero hg_eval
    intro n
    induction n with
    | zero =>
      intro g hdeg hg0 heval
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hg0 heval
      rw [Polynomial.aeval_C] at heval
      change f (g.coeff 0) = 0 at heval
      have hc0 : g.coeff 0 = 0 := hf (heval.trans (map_zero f).symm)
      exact (hg0 (by simp [hc0])).elim
    | succ n ih =>
      intro g hdeg hg0 heval
      by_cases hc0 : g.coeff 0 = 0
      · have hX : Polynomial.X ∣ g := Polynomial.X_dvd_iff.mpr hc0
        obtain ⟨g', rfl⟩ := hX
        have hg'0 : g' ≠ 0 := fun h => hg0 (by simp [h])
        have hdeg' : g'.natDegree ≤ n := by
          rw [Polynomial.natDegree_X_mul hg'0] at hdeg
          omega
        have heval' : Polynomial.aeval t g' = 0 := by
          rw [map_mul, Polynomial.aeval_X] at heval
          exact (mul_eq_zero.mp heval).resolve_left ht0
        exact ih g' hdeg' hg'0 heval'
      · let g₁ : Polynomial P := g.divX
        have hdecomp : g = Polynomial.C (g.coeff 0) + Polynomial.X * g₁ := by
          rw [add_comm]
          exact (Polynomial.X_mul_divX_add g).symm
        have heval2 : f (g.coeff 0) + t * Polynomial.aeval t g₁ = 0 := by
          have := congrArg (Polynomial.aeval t) hdecomp
          rw [heval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at this
          exact this.symm
        refine ⟨g.coeff 0, -Polynomial.aeval t g₁, hc0, ?_⟩
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_left heval2
  obtain ⟨p, q, hp0, hpq⟩ := hex
  have hdiv : algebraMap S (FractionRing S) s / algebraMap S (FractionRing S) t =
      (algebraMap P (FractionRing P) p)⁻¹ • algebraMap S (FractionRing S) (s * q) := by
    have htF : algebraMap S (FractionRing S) t ≠ 0 := by
      rw [← map_zero (algebraMap S (FractionRing S))]
      exact (IsFractionRing.injective S (FractionRing S)).ne ht0
    have hpF : fracMap f hf (algebraMap P (FractionRing P) p) =
        algebraMap S (FractionRing S) t * algebraMap S (FractionRing S) q := by
      rw [fracMap_algebraMap, hpq, map_mul]
    have hpF_ne : algebraMap P (FractionRing P) p ≠ 0 := by
      rw [← map_zero (algebraMap P (FractionRing P))]
      exact (IsFractionRing.injective P (FractionRing P)).ne hp0
    change algebraMap S (FractionRing S) s / algebraMap S (FractionRing S) t =
      fracMap f hf (algebraMap P (FractionRing P) p)⁻¹ * algebraMap S (FractionRing S) (s * q)
    rw [map_inv₀, hpF, map_mul]
    have hqF_ne : algebraMap S (FractionRing S) q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hpF
      exact ((map_ne_zero (fracMap f hf)).mpr hpF_ne) hpF
    field_simp [htF, hqF_ne]
  rw [hdiv]
  exact Submodule.smul_mem _ _ (hS_in (s * q))

/-- Helper: if `g : B → R` is a free `P`-basis of `R` (domains, `f : P ↪ R` finite),
then `[Frac R : Frac P] = Fintype.card B`. -/
theorem frac_finrank_of_moduleBasis {P R B : Type} [CommRing P] [IsDomain P]
    [CommRing R] [IsDomain R] [Fintype B]
    (f : P →+* R) (hf : Function.Injective f) (hfin : f.Finite)
    (b : letI : Algebra P R := f.toAlgebra; Module.Basis B P R) :
    letI : Algebra (FractionRing P) (FractionRing R) := (fracMap f hf).toAlgebra
    Module.finrank (FractionRing P) (FractionRing R) = Fintype.card B := by
  classical
  let algPR : Algebra P R := f.toAlgebra
  let algFPFR : Algebra (FractionRing P) (FractionRing R) := (fracMap f hf).toAlgebra
  let v : B → FractionRing R := fun i => algebraMap R (FractionRing R) (b i)
  have hsp : Submodule.span (FractionRing P) (Set.range v) = ⊤ :=
    frac_span_of_finite f hf hfin b.span_eq
  have hli : LinearIndependent (FractionRing P) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose num den hden_mem hcd using fun j : B => IsFractionRing.div_surjective (A := P) (c j)
    let D : P := ∏ j : B, den j
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (hden_mem j)
    let a : B → P := fun j => num j * ∏ k ∈ Finset.univ.erase j, den k
    have hDa : ∀ j : B, algebraMap P (FractionRing P) D * c j = algebraMap P (FractionRing P) (a j) := by
      intro j
      have hprod : D = den j * ∏ k ∈ Finset.univ.erase j, den k :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ j)).symm
      rw [← hcd j, hprod, map_mul]
      have hden0 : algebraMap P (FractionRing P) (den j) ≠ 0 := by
        rw [← map_zero (algebraMap P (FractionRing P))]
        exact (IsFractionRing.injective P (FractionRing P)).ne (nonZeroDivisors.ne_zero (hden_mem j))
      rw [mul_assoc, mul_comm (algebraMap P (FractionRing P) (∏ k ∈ Finset.univ.erase j, den k)),
        ← mul_assoc, mul_div_cancel₀ _ hden0, ← map_mul]
    have hsumR : ∑ j : B, a j • b j = 0 := by
      apply IsFractionRing.injective R (FractionRing R)
      rw [map_zero, map_sum]
      have hsm : ∀ j : B, algebraMap R (FractionRing R) (a j • b j) =
          algebraMap P (FractionRing P) (a j) • v j := fun j => by
        change algebraMap R (FractionRing R) (f (a j) * b j) =
          fracMap f hf (algebraMap P (FractionRing P) (a j)) * algebraMap R (FractionRing R) (b j)
        rw [fracMap_algebraMap, map_mul]
      simp_rw [hsm, ← hDa, mul_smul, ← Finset.smul_sum, hc, smul_zero]
    have hai : a i = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent a hsumR i
    have hDF : algebraMap P (FractionRing P) D ≠ 0 := by
      rw [← map_zero (algebraMap P (FractionRing P))]
      exact (IsFractionRing.injective P (FractionRing P)).ne hD0
    have hmul0 : algebraMap P (FractionRing P) D * c i = 0 := by
      rw [hDa i, hai, map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hDF
  exact Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)

/-- **Generic Rank = Cone Degree via the Sandwich `f · S ⊆ M ⊆ S`**:
For ANY linear Noether normalization `P₁ = K[ℓ₁,…,ℓ_m] ↪ S` (`ℓ_i ∈ S_1`) of a
connected positively graded domain `S`, the projective cone degree `deg Z` exists
and equals the generic field extension degree `[Frac S : Frac P₁]`. -/
theorem hasConeDegree_eq_frac_finrank
    {σ K S : Type} [Field K] [CommRing S] [Algebra K S] [IsDomain S]
    [Fintype σ] {HS : ℤ → S → Prop} (GS : Grading (algebraMap K S) HS)
    (hc : Connected K HS) {ℓ : σ → S} (hℓ : Normalize.Normalized (GS.part 1) ℓ) :
    letI : Algebra (FractionRing (MvPolynomial σ K)) (FractionRing S) :=
      (fracMap (aeval (R := K) ℓ).toRingHom hℓ.2.1).toAlgebra
    HasConeDegree GS (Fintype.card σ)
      (Module.finrank (FractionRing (MvPolynomial σ K)) (FractionRing S)) := by
  classical
  let P := MvPolynomial σ K
  let φ : P →+* S := (aeval (R := K) ℓ).toRingHom
  have hφ_inj : Function.Injective φ := hℓ.2.1
  have hφ_fin : φ.Finite := hℓ.2.2
  let algPS : Algebra P S := φ.toAlgebra
  let algFPFS : Algebra (FractionRing P) (FractionRing S) := (fracMap φ hφ_inj).toAlgebra
  have hmodS : Module.Finite P S := RingHom.finite_algebraMap.mp hφ_fin
  -- Handle `m = 0` (`IsEmpty σ`) separately.
  unfold HasConeDegree
  by_cases hm0 : Fintype.card σ = 0
  · rw [ite_eq_left hm0]
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hm0
    -- Every `s ∈ S` is in `K` (because `S` is integral over `K`, connected, and a domain).
    have hsurjK : Function.Surjective (algebraMap K S) := by
      have : Algebra.IsIntegral P S := Algebra.IsIntegral.of_finite P S
      have hP_K : ∀ p : P, ∃ c : K, φ p = algebraMap K S c := fun p =>
        ⟨MvPolynomial.constantCoeff p, by
          have hp : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
            ext m
            have hm : m = 0 := Subsingleton.elim m 0
            subst hm
            rw [MvPolynomial.coeff_C, ite_eq_left rfl]
            rfl
          conv_lhs => rw [hp]
          change MvPolynomial.aeval (R := K) ℓ (MvPolynomial.C (MvPolynomial.constantCoeff p)) = _
          rw [MvPolynomial.aeval_C]⟩
      have hpos0 : ∀ (q : ℤ) (x : S), 0 < q → HS q x → x = 0 := by
        intro q x hq hx
        obtain ⟨g, hg_mon, hg_eval⟩ := Algebra.IsIntegral.isIntegral (R := P) x
        have hlead : x ^ g.natDegree = 0 := by
          have hproj := congrArg (GS.proj ((g.natDegree : ℤ) * q)) hg_eval
          rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at hproj
          have hterm : ∀ i ∈ Finset.range (g.natDegree + 1),
              GS.proj ((g.natDegree : ℤ) * q) (φ (g.coeff i) * x ^ i) =
              if i = g.natDegree then x ^ g.natDegree else 0 := by
            intro i _
            obtain ⟨c, hc'⟩ := hP_K (g.coeff i)
            rw [hc', ← Algebra.smul_def, GS.smul, GS.on_pure (GS.power hx i)]
            by_cases hig : i = g.natDegree
            · subst hig
              have hcoeff : g.coeff g.natDegree = 1 := hg_mon.leadingCoeff
              have hc1 : c = 1 := (algebraMap K S).injective (by rw [← hc', hcoeff, map_one, map_one])
              simp [hc1]
            · have hne : (g.natDegree : ℤ) * q ≠ (i : ℤ) * q := by
                intro heq
                exact hig (by exact_mod_cast (mul_right_cancel₀ (by omega : q ≠ 0) heq).symm)
              rw [ite_eq_right hne, ite_eq_right hig, smul_zero]
          change (∑ i ∈ Finset.range (g.natDegree + 1),
            GS.proj ((g.natDegree : ℤ) * q) (φ (g.coeff i) * x ^ i)) = 0 at hproj
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hproj
          simpa using hproj
        exact eq_zero_of_pow_eq_zero hlead
      intro x
      obtain ⟨T, hT⟩ := GS.decompose x
      have hzero : ∀ q ∈ T, q ≠ 0 → GS.proj q x = 0 := fun q _ hq => by
        rcases lt_or_gt_of_ne hq with hlt | hgt
        · exact GS.positive hlt (GS.homogeneous q x)
        · exact hpos0 q _ hgt (GS.homogeneous q x)
      have hx0 : x = GS.proj 0 x := by
        by_cases h0 : (0 : ℤ) ∈ T
        · conv_lhs => rw [← hT]
          exact Finset.sum_eq_single 0 (fun q hq hq0 => hzero q hq hq0) (fun h => (h h0).elim)
        · have hxx : x = 0 := by
            rw [← hT]
            exact Finset.sum_eq_zero fun q hq => hzero q hq (fun heq => h0 (heq ▸ hq))
          rw [hxx, map_zero]
      obtain ⟨c, hc'⟩ := hc (GS.proj 0 x) (GS.homogeneous 0 x)
      exact ⟨c, hc'.trans hx0.symm⟩
    have hφ_surj : Function.Surjective φ := fun s => by
      obtain ⟨c, rfl⟩ := hsurjK s
      exact ⟨MvPolynomial.C c, by change MvPolynomial.aeval (R := K) ℓ (MvPolynomial.C c) = _; rw [MvPolynomial.aeval_C]⟩
    have h1basis : Module.Basis Unit P S :=
      Module.Basis.mk
        (v := fun _ => (1 : S))
        (by
          rw [Fintype.linearIndependent_iff]
          intro c hc _
          have h1 : φ (c ()) * 1 = 0 := by
            simp only [Finset.univ_unique, Finset.sum_singleton] at hc
            exact hc
          rw [mul_one] at h1
          exact hφ_inj (by rwa [map_zero]))
        (by
          intro s _
          obtain ⟨p, rfl⟩ := hφ_surj s
          refine Submodule.mem_span_range_iff_exists_fun P |>.mpr ⟨fun _ => p, ?_⟩
          change ∑ _ : Unit, φ p * 1 = φ p
          simp)
    exact frac_finrank_of_moduleBasis φ hφ_inj hφ_fin h1basis
  -- Now `m = Fintype.card σ > 0`!
  rw [ite_eq_right hm0]
  have hm : 0 < Fintype.card σ := Nat.pos_of_ne_zero hm0
  -- Step 1: Collect a finite set of homogeneous `P`-module generators of `S`.
  obtain ⟨T₀, hT₀⟩ := Module.Finite.fg_top (R := P) (M := S)
  choose DT hDT using fun x : S => GS.decompose x
  let homGenFin : Finset S := T₀.biUnion fun x => (DT x).image fun q => GS.proj q x
  have hhomGen_span : Submodule.span P (homGenFin : Set S) = ⊤ := by
    rw [eq_top_iff]
    intro s _hs
    clear _hs
    have hs : s ∈ Submodule.span P (T₀ : Set S) := hT₀ ▸ Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem x hx =>
      rw [← hDT x]
      refine Submodule.sum_mem _ fun q hq => Submodule.subset_span ?_
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul p _ _ hx => exact Submodule.smul_mem _ p hx
  -- Index nonzero homogeneous generators with their nonnegative degrees.
  let U := {x : S // x ∈ homGenFin ∧ x ≠ 0}
  have hU_deg : ∀ u : U, ∃ q : ℕ, HS q u.val := by
    rintro ⟨x, hx, hne⟩
    obtain ⟨y, _, hmem⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hmem
    have hq_nn : 0 ≤ q := by
      by_contra hlt
      push Not at hlt
      exact hne (GS.positive hlt (GS.homogeneous q y))
    exact ⟨q.toNat, by rw [Int.toNat_of_nonneg hq_nn]; exact GS.homogeneous q y⟩
  choose uDeg huDeg using hU_deg
  have hU_span : Submodule.span P (Set.range (Subtype.val : U → S)) = ⊤ := by
    rw [eq_top_iff, ← hhomGen_span]
    refine Submodule.span_le.mpr fun x hx => ?_
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨x, hx, hx0⟩, rfl⟩
  -- Step 2: Extract a `FractionRing P`-basis of `FractionRing S` from `{u.val | u : U}`!
  have hFrac_span : Submodule.span (FractionRing P)
      (Set.range (fun u : U => algebraMap S (FractionRing S) u.val)) = ⊤ :=
    frac_span_of_finite φ hφ_inj hφ_fin hU_span
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent (FractionRing P)
    (Set.range (fun u : U => algebraMap S (FractionRing S) u.val))
  have hI_top : Submodule.span (FractionRing P) I = ⊤ := by
    rw [hI_span, hFrac_span]
  have hfinU : Finite U :=
    Finite.of_injective (fun u : U => (⟨u.val, u.property.1⟩ : ↥homGenFin))
      (fun _ _ h => Subtype.ext (congrArg (fun y : ↥homGenFin => y.val) h))
  let : Fintype U := Fintype.ofFinite U
  have hI_fin : I.Finite := (Set.finite_range _).subset hI_sub
  let : Fintype ↥I := hI_fin.fintype
  let B_frac : Module.Basis ↥I (FractionRing P) (FractionRing S) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_top])
  have hd_eq : Module.finrank (FractionRing P) (FractionRing S) = Fintype.card ↥I :=
    Module.finrank_eq_card_basis B_frac
  choose eU heU using fun i : ↥I => hI_sub i.property
  let e : ↥I → S := fun i => (eU i).val
  let eDeg : ↥I → ℕ := fun i => uDeg (eU i)
  have he_hom : ∀ i : ↥I, HS (eDeg i) (e i) := fun i => huDeg (eU i)
  have he_li_P : LinearIndependent P e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcF : ∑ j : ↥I, algebraMap P (FractionRing P) (c j) • B_frac j = 0 := by
      have h0 := congrArg (algebraMap S (FractionRing S)) hc
      rw [map_zero, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Module.Basis.mk_apply]
      change fracMap φ hφ_inj (algebraMap P (FractionRing P) (c j)) * (j : FractionRing S) =
        algebraMap S (FractionRing S) (φ (c j) * e j)
      rw [fracMap_algebraMap, ← heU j, map_mul]
    have hci := Fintype.linearIndependent_iff.mp B_frac.linearIndependent
      (fun j => algebraMap P (FractionRing P) (c j)) hcF i
    exact IsFractionRing.injective P (FractionRing P) (by simpa using hci)
  -- Step 3: Build the free graded `P`-submodule `M = span_P (range e) ⊆ S`.
  let M : Submodule P S := Submodule.span P (Set.range e)
  -- Show `P` homogeneity: `φ p` for homogeneous `p` of degree `r` lies in `GS.part r`.
  have hφ_mon : ∀ (m : σ →₀ ℕ) (c : K),
      HS ((Finsupp.degree m : ℕ) : ℤ) (φ (MvPolynomial.monomial m c)) := by
    intro m c
    change HS _ (aeval (R := K) ℓ (MvPolynomial.monomial m c))
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    have hprod := GS.prod (q := fun i => (m i : ℤ) * 1) (u := fun i => (ℓ i) ^ m i)
      m.support (fun i => GS.power (hℓ.1 i) (m i))
    have hsum : ∑ i ∈ m.support, (m i : ℤ) * 1 = ((Finsupp.degree m : ℕ) : ℤ) := by
      rw [Finsupp.degree_eq_sum]
      simp only [mul_one, Nat.cast_sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hsum] at hprod
    have hsc := GS.multiply (GS.scalar c) hprod
    simpa only [zero_add] using hsc
  have hφ_hom : ∀ (r : ℕ) (p : P), p.IsHomogeneous r → HS (r : ℤ) (φ p) := by
    intro r p hp
    rw [p.as_sum, map_sum]
    change (∑ m ∈ p.support, φ (MvPolynomial.monomial m (p.coeff m))) ∈ GS.part (r : ℤ)
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdegm : Finsupp.degree m = r := by
      have hw := hp (Finsupp.mem_support_iff.mp hm)
      rw [Finsupp.degree_eq_sum, ← hw]
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one]
      exact (Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi).symm
    rw [← hdegm]
    exact hφ_mon m (p.coeff m)
  -- Show `M` is stable under `GS.proj q`:
  have hM_proj : ∀ (q : ℤ) (x : S), x ∈ M → GS.proj q x ∈ M := by
    intro q x hx
    induction hx using Submodule.span_induction generalizing q with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [GS.on_pure (he_hom i)]
      split_ifs
      · exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ (hx q) (hy q)
    | smul p y _ hy =>
      -- Decompose `p` into homogeneous components `p = ∑ r, homogeneousComponent r p`.
      have hp_sum : p = ∑ r ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent r p :=
        (MvPolynomial.sum_homogeneousComponent p).symm
      change GS.proj q (φ p * y) ∈ M
      rw [hp_sum, map_sum, Finset.sum_mul, map_sum]
      refine Submodule.sum_mem _ fun r _ => ?_
      have hhom : HS (r : ℤ) (φ (MvPolynomial.homogeneousComponent r p)) :=
        hφ_hom r _ (MvPolynomial.homogeneousComponent_isHomogeneous r p)
      rw [GS.times hhom]
      exact Submodule.smul_mem M (MvPolynomial.homogeneousComponent r p) (hy (q - r))
  -- Step 4: For each `u : U`, find a nonzero HOMOGENEOUS `g_u ∈ P` with `g_u • u.val ∈ M`.
  have hex_hom_clear : ∀ u : U, ∃ (g : P) (a : ℕ), g ≠ 0 ∧ g.IsHomogeneous a ∧ g • u.val ∈ M := by
    intro u
    -- Express `algebraMap S (FractionRing S) u.val` in the basis `B_frac`.
    let coeff := B_frac.repr (algebraMap S (FractionRing S) u.val)
    choose num den hden_mem hcd using fun i : ↥I => IsFractionRing.div_surjective (A := P) (coeff i)
    let f₀ : P := ∏ i : ↥I, den i
    have hf₀_ne : f₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      nonZeroDivisors.ne_zero (hden_mem i)
    let cP : ↥I → P := fun i => num i * ∏ j ∈ Finset.univ.erase i, den j
    have hfc : ∀ i : ↥I, algebraMap P (FractionRing P) f₀ * coeff i =
        algebraMap P (FractionRing P) (cP i) := by
      intro i
      have hprod : f₀ = den i * ∏ j ∈ Finset.univ.erase i, den j :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
      rw [← hcd i, hprod, map_mul]
      have hden0 : algebraMap P (FractionRing P) (den i) ≠ 0 := by
        rw [← map_zero (algebraMap P (FractionRing P))]
        exact (IsFractionRing.injective P (FractionRing P)).ne (nonZeroDivisors.ne_zero (hden_mem i))
      rw [mul_assoc, mul_comm (algebraMap P (FractionRing P) (∏ j ∈ Finset.univ.erase i, den j)),
        ← mul_assoc, mul_div_cancel₀ _ hden0, ← map_mul]
    have hf₀_mem : f₀ • u.val ∈ M := by
      have heqS : f₀ • u.val = ∑ i : ↥I, cP i • e i := by
        apply IsFractionRing.injective S (FractionRing S)
        have hsum_repr := B_frac.sum_repr (algebraMap S (FractionRing S) u.val)
        have hLHS : algebraMap S (FractionRing S) (f₀ • u.val) =
            algebraMap P (FractionRing P) f₀ • algebraMap S (FractionRing S) u.val := by
          change algebraMap S (FractionRing S) (φ f₀ * u.val) =
            fracMap φ hφ_inj (algebraMap P (FractionRing P) f₀) * algebraMap S (FractionRing S) u.val
          rw [fracMap_algebraMap, map_mul]
        rw [hLHS, ← hsum_repr, Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Module.Basis.mk_apply]
        change algebraMap P (FractionRing P) f₀ • (coeff i • (i : FractionRing S)) =
          algebraMap S (FractionRing S) (φ (cP i) * e i)
        rw [smul_smul, hfc i]
        change fracMap φ hφ_inj (algebraMap P (FractionRing P) (cP i)) * (i : FractionRing S) = _
        rw [fracMap_algebraMap, ← heU i]
        change algebraMap S (FractionRing S) (φ (cP i)) * algebraMap S (FractionRing S) (e i) =
          algebraMap S (FractionRing S) (φ (cP i) * e i)
        exact (map_mul (algebraMap S (FractionRing S)) (φ (cP i)) (e i)).symm
      rw [heqS]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    -- Pick a nonzero homogeneous component `g = homogeneousComponent a f₀` of `f₀`!
    have hex_a : ∃ a ∈ Finset.range (f₀.totalDegree + 1), MvPolynomial.homogeneousComponent a f₀ ≠ 0 := by
      by_contra! hall
      exact hf₀_ne (by
        rw [← MvPolynomial.sum_homogeneousComponent f₀]
        exact Finset.sum_eq_zero hall)
    obtain ⟨a, _, ha_ne⟩ := hex_a
    let g := MvPolynomial.homogeneousComponent a f₀
    refine ⟨g, a, ha_ne, MvPolynomial.homogeneousComponent_isHomogeneous a f₀, ?_⟩
    have hprojM := hM_proj ((a : ℤ) + (uDeg u : ℤ)) (f₀ • u.val) hf₀_mem
    have hproj_eq : GS.proj ((a : ℤ) + (uDeg u : ℤ)) (f₀ • u.val) = g • u.val := by
      change GS.proj ((a : ℤ) + (uDeg u : ℤ)) (φ f₀ * u.val) = φ g * u.val
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f₀]
      rw [map_sum, Finset.sum_mul, map_sum]
      rw [Finset.sum_eq_single a]
      · exact GS.fixed (GS.multiply (hφ_hom a g (MvPolynomial.homogeneousComponent_isHomogeneous a f₀))
          (huDeg u))
      · intro r _ hra
        rw [GS.on_pure (GS.multiply (hφ_hom r _ (MvPolynomial.homogeneousComponent_isHomogeneous r f₀))
          (huDeg u)), ite_eq_right (by omega)]
      · intro ha_not
        have : g = 0 := by
          dsimp only [g]
          exact MvPolynomial.homogeneousComponent_eq_zero _ _ (by
            rw [Finset.mem_range] at ha_not; omega)
        exact (ha_ne this).elim
    rwa [hproj_eq] at hprojM
  choose gU aU hgU_ne hgU_hom hgU_mem using hex_hom_clear
  -- Product `f = ∏_{u : U} gU u`: nonzero, homogeneous of degree `a = ∑ aU u`, with `f • S ⊆ M`!
  let f : P := ∏ u : U, gU u
  let a : ℕ := ∑ u : U, aU u
  have hf_ne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hgU_ne u
  have hf_hom : f.IsHomogeneous a := by
    change (∏ u ∈ (Finset.univ : Finset U), gU u).IsHomogeneous (∑ u ∈ (Finset.univ : Finset U), aU u)
    induction (Finset.univ : Finset U) using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one σ K
    | @insert u T hu ih =>
      rw [Finset.prod_insert hu, Finset.sum_insert hu]
      exact (hgU_hom u).mul ih
  have hf_HS : HS (a : ℤ) (φ f) := hφ_hom a f hf_hom
  have hfS_le_M : ∀ s : S, f • s ∈ M := by
    intro s
    have hs : s ∈ Submodule.span P (Set.range (Subtype.val : U → S)) := hU_span ▸ Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, rfl⟩ := hy
      have hfac : f = (∏ v ∈ Finset.univ.erase u, gU v) * gU u := by
        rw [mul_comm]
        exact (Finset.mul_prod_erase Finset.univ gU (Finset.mem_univ u)).symm
      rw [hfac, mul_smul]
      exact Submodule.smul_mem M _ (hgU_mem u)
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul p _ _ hx => rw [smul_comm]; exact Submodule.smul_mem M p hx
  -- Step 5: Compute exact `K`-dimension AND finite-dimensionality of `M_n := M ⊓ GS.part n`!
  let M_part (n : ℕ) : Submodule K S := (M.restrictScalars K) ⊓ GS.part (n : ℤ)
  have hM_fin_and_rank : ∀ n : ℕ, Module.Finite K (M_part n) ∧ Module.finrank K (M_part n) =
      ∑ i : ↥I, (if eDeg i ≤ n then Nat.choose (n - eDeg i + (Fintype.card σ - 1)) (Fintype.card σ - 1) else 0) := by
    intro n
    let Idx := Σ i : ↥I, {m : σ →₀ ℕ // Finsupp.degree m + eDeg i = n}
    let v : Idx → M_part n := fun ⟨i, ⟨m, hm⟩⟩ =>
      ⟨φ (MvPolynomial.monomial m (1 : K)) * e i,
        ⟨Submodule.smul_mem M (MvPolynomial.monomial m (1 : K)) (Submodule.subset_span ⟨i, rfl⟩),
          by
            change HS (n : ℤ) _
            have h1 := GS.multiply (hφ_mon m (1 : K)) (he_hom i)
            simpa only [← Nat.cast_add, hm] using h1⟩⟩
    have hli : LinearIndependent K v := by
      rw [linearIndependent_iff']
      intro T c hc k hk
      have hcS : ∑ x ∈ T, c x • (φ (MvPolynomial.monomial x.2.val 1) * e x.1) = 0 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
          congrArg Subtype.val hc
      let polyCoeff (i : ↥I) : P :=
        ∑ x ∈ T.filter (fun x : Idx => x.1 = i), MvPolynomial.monomial x.2.val (c x)
      have hPsum : ∑ i : ↥I, polyCoeff i • e i = 0 := by
        rw [← hcS]
        have hpart : ∑ x ∈ T, c x • (φ (MvPolynomial.monomial x.2.val 1) * e x.1) =
            ∑ i : ↥I, ∑ x ∈ T.filter (fun x : Idx => x.1 = i),
              c x • (φ (MvPolynomial.monomial x.2.val 1) * e x.1) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        rw [hpart]
        refine Finset.sum_congr rfl fun i _ => ?_
        change φ (polyCoeff i) * e i = _
        dsimp only [polyCoeff]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxi : x.1 = i := (Finset.mem_filter.mp hx).2
        rcases x with ⟨xi, ⟨m, hm⟩⟩
        dsimp only at hxi ⊢
        subst hxi
        have hmon_eq : MvPolynomial.monomial m (c ⟨xi, ⟨m, hm⟩⟩) =
            c ⟨xi, ⟨m, hm⟩⟩ • MvPolynomial.monomial m (1 : K) := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hmon_eq]
        change (aeval (R := K) ℓ) (c _ • MvPolynomial.monomial m (1 : K)) * e xi = _
        rw [map_smul, smul_mul_assoc]
        rfl
      have hzero_poly := Fintype.linearIndependent_iff.mp he_li_P polyCoeff hPsum k.1
      have hcoeff := congrArg (fun p : P => p.coeff k.2.val) hzero_poly
      rw [show (0 : P).coeff k.2.val = 0 from rfl] at hcoeff
      dsimp only [polyCoeff] at hcoeff
      rw [MvPolynomial.coeff_sum] at hcoeff
      rw [Finset.sum_eq_single k] at hcoeff
      · simpa using hcoeff
      · intro x hx hxk
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro hmeq
        apply hxk
        have hx1 : x.1 = k.1 := (Finset.mem_filter.mp hx).2
        cases x with
        | mk xi xm =>
          cases k with
          | mk ki km =>
            dsimp only at hx1 hmeq
            subst hx1
            congr 1
            exact Subtype.ext hmeq
      · intro hkn
        exact (hkn (Finset.mem_filter.mpr ⟨hk, rfl⟩)).elim
    have hsp : Submodule.span K (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hxM, hxH⟩ _
      let hM_basis : Module.Basis ↥I P M := Module.Basis.span he_li_P
      let reprP := hM_basis.repr ⟨x, hxM⟩
      have hx_eq : x = ∑ i : ↥I, φ (reprP i) * e i := by
        have h1 := congrArg Subtype.val (hM_basis.sum_repr ⟨x, hxM⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        change reprP i • ((hM_basis i : S)) = φ (reprP i) * e i
        rw [Module.Basis.span_apply]
        rfl
      have hx_proj : x = ∑ i : ↥I, ∑ m ∈ (reprP i).support.filter (fun m => Finsupp.degree m + eDeg i = n),
          (reprP i).coeff m • (φ (MvPolynomial.monomial m (1 : K)) * e i) := by
        conv_lhs => rw [← GS.fixed hxH, hx_eq, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [(reprP i).as_sum]
        rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hmon_smul : φ (MvPolynomial.monomial m ((reprP i).coeff m)) * e i =
            (reprP i).coeff m • (φ (MvPolynomial.monomial m (1 : K)) * e i) := by
          change aeval (R := K) ℓ (MvPolynomial.monomial m ((reprP i).coeff m)) * e i =
            (reprP i).coeff m • (aeval (R := K) ℓ (MvPolynomial.monomial m (1 : K)) * e i)
          rw [← smul_mul_assoc, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hmon_smul, GS.smul]
        have hhom := GS.multiply (hφ_mon m (1 : K)) (he_hom i)
        rw [← Nat.cast_add] at hhom
        rw [GS.on_pure hhom]
        by_cases hdeg : Finsupp.degree m + eDeg i = n
        · rw [ite_eq_left (by omega), ite_eq_left hdeg]
        · rw [ite_eq_right (by omega), ite_eq_right hdeg, smul_zero]
      have hx_sub : (⟨x, hxM, hxH⟩ : M_part n) =
          ∑ i : ↥I, ∑ m ∈ ((reprP i).support.filter (fun m => Finsupp.degree m + eDeg i = n)).attach,
            (reprP i).coeff m.val • v ⟨i, ⟨m.val, (Finset.mem_filter.mp m.property).2⟩⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
        conv_lhs => rw [hx_proj]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Finset.sum_attach _ (fun m => (reprP i).coeff m • (φ (MvPolynomial.monomial m 1) * e i))).symm
      rw [hx_sub]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ⟨m.val, (Finset.mem_filter.mp m.property).2⟩⟩, rfl⟩)
    have hfinF : ∀ i : ↥I, Finite {m : σ →₀ ℕ // Finsupp.degree m + eDeg i = n} := fun i => by
      refine Finite.of_injective (fun m : {m : σ →₀ ℕ // Finsupp.degree m + eDeg i = n} =>
        (fun j : σ => (⟨m.val j, by have := Finsupp.le_degree j m.val; omega⟩ : Fin (n + 1)))) ?_
      intro m₁ m₂ h
      apply Subtype.ext
      ext j
      exact congrArg (fun f : σ → Fin (n + 1) => (f j).val) h
    let (i : ↥I) : Fintype {m : σ →₀ ℕ // Finsupp.degree m + eDeg i = n} := Fintype.ofFinite _
    let bM : Module.Basis Idx K (M_part n) := Module.Basis.mk hli hsp.ge
    refine ⟨Module.Finite.of_basis bM, ?_⟩
    rw [Module.finrank_eq_card_basis bM]
    change Fintype.card (Σ i : ↥I, {m : σ →₀ ℕ // Finsupp.degree m + eDeg i = n}) = _
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.card_eq_fintype_card]
    by_cases hle : eDeg i ≤ n
    · rw [ite_eq_left hle, ← card_finsupp_degree_eq_choose hm (n - eDeg i)]
      refine Nat.card_congr
        { toFun := fun ⟨m, hm'⟩ => ⟨m, by omega⟩
          invFun := fun ⟨m, hm'⟩ => ⟨m, by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · rw [ite_eq_right hle]
      let : IsEmpty {m : σ →₀ ℕ // Finsupp.degree m + eDeg i = n} :=
        ⟨fun ⟨_, hm'⟩ => hle (by omega)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  -- Step 6: Sandwich `finrank K (M_part n) ≤ finrank K (GS.part n) ≤ finrank K (M_part (n + a))`!
  have hS_sandwich : ∀ n : ℕ,
      Module.finrank K (M_part n) ≤ Module.finrank K (GS.part (n : ℤ)) ∧
      Module.finrank K (GS.part (n : ℤ)) ≤ Module.finrank K (M_part (n + a)) := by
    intro n
    have : Module.Finite K (M_part (n + a)) := (hM_fin_and_rank (n + a)).1
    let mulF : GS.part (n : ℤ) →ₗ[K] M_part (n + a) :=
      { toFun := fun ⟨x, hx⟩ => ⟨φ f * x, ⟨hfS_le_M x, by
          change HS ((n + a : ℕ) : ℤ) _
          have h1 := GS.multiply hf_HS hx
          simpa only [← Nat.cast_add, add_comm a n] using h1⟩⟩
        map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
        map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) }
    have hmulF_inj : Function.Injective mulF := by
      intro ⟨x₁, _⟩ ⟨x₂, _⟩ heq
      have h1 : φ f * x₁ = φ f * x₂ := congrArg Subtype.val heq
      have hφf_ne : φ f ≠ 0 := fun hz => hf_ne (hφ_inj (by rwa [map_zero]))
      exact Subtype.ext (mul_left_cancel₀ hφf_ne h1)
    have : Module.Finite K (GS.part (n : ℤ)) := Module.Finite.of_injective mulF hmulF_inj
    exact ⟨Submodule.finrank_mono inf_le_right, LinearMap.finrank_le_finrank_of_injective hmulF_inj⟩
  -- Step 7: Pass to the rational ε-N limit!
  have hM_lim : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(Module.finrank K (M_part n) : ℚ) /
        (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) -
        (Fintype.card ↥I : ℚ)| < ε := by
    intro ε hε
    by_cases hI0 : Fintype.card ↥I = 0
    · refine ⟨0, fun n _ => ?_⟩
      have : IsEmpty ↥I := Fintype.card_eq_zero_iff.mp hI0
      rw [(hM_fin_and_rank n).2, hI0]
      simp [hε]
    · have hIpos : (0 : ℚ) < (Fintype.card ↥I : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hI0
      have hε_each : ∀ i : ↥I, ∃ Ni : ℕ, ∀ n ≥ Ni,
          |((if eDeg i ≤ n then Nat.choose (n - eDeg i + (Fintype.card σ - 1)) (Fintype.card σ - 1) else 0 : ℕ) : ℚ) /
            (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) - 1| <
            ε / (Fintype.card ↥I : ℚ) :=
        fun i => choose_shift_ratio_limit (Fintype.card σ) (eDeg i) hm
          (ε / (Fintype.card ↥I : ℚ)) (div_pos hε hIpos)
      choose Ni hNi using hε_each
      refine ⟨Finset.univ.sup Ni, fun n hn => ?_⟩
      rw [(hM_fin_and_rank n).2, Nat.cast_sum]
      have hsum_div : (∑ i : ↥I, ((if eDeg i ≤ n then Nat.choose (n - eDeg i + (Fintype.card σ - 1)) (Fintype.card σ - 1) else 0 : ℕ) : ℚ)) /
          (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) =
          ∑ i : ↥I, ((if eDeg i ≤ n then Nat.choose (n - eDeg i + (Fintype.card σ - 1)) (Fintype.card σ - 1) else 0 : ℕ) : ℚ) /
            (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) := by
        simp_rw [div_eq_mul_inv]
        exact Finset.sum_mul _ _ _
      rw [hsum_div]
      have hcard_sum : (Fintype.card ↥I : ℚ) = ∑ _i : ↥I, (1 : ℚ) := by simp
      rw [hcard_sum, ← Finset.sum_sub_distrib]
      calc |∑ i : ↥I, (((if eDeg i ≤ n then Nat.choose (n - eDeg i + (Fintype.card σ - 1)) (Fintype.card σ - 1) else 0 : ℕ) : ℚ) /
              (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) - 1)|
          ≤ ∑ i : ↥I, |((if eDeg i ≤ n then Nat.choose (n - eDeg i + (Fintype.card σ - 1)) (Fintype.card σ - 1) else 0 : ℕ) : ℚ) /
              (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) - 1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : ↥I, (ε / (Fintype.card ↥I : ℚ)) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
              (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hI0))) fun i _ => ?_
            exact hNi i n (le_trans (Finset.le_sup (f := Ni) (Finset.mem_univ i)) hn)
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hIpos)]
  intro ε hε
  rw [hd_eq]
  set dQ : ℚ := (Fintype.card ↥I : ℚ)
  have hε1 : 0 < ε / 2 := by linarith
  have hε2 : 0 < ε / (2 * (dQ + 1)) := by positivity
  obtain ⟨N₁, hN₁⟩ := hM_lim (min (ε / 2) 1) (lt_min hε1 (by norm_num))
  obtain ⟨N₂, hN₂⟩ := choose_add_ratio_limit (Fintype.card σ) a hm (ε / (2 * (dQ + 1))) hε2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hN₁n : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hN₂n : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hch_pos : (0 : ℚ) < (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hch_a_pos : (0 : ℚ) < (Nat.choose (n + a + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hlo : (Module.finrank K (M_part n) : ℚ) /
      (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) ≤
      (Module.finrank K (GS.part (n : ℤ)) : ℚ) /
      (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hS_sandwich n).1) (le_of_lt hch_pos)
  have hhi : (Module.finrank K (GS.part (n : ℤ)) : ℚ) /
      (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) ≤
      ((Module.finrank K (M_part (n + a)) : ℚ) /
        (Nat.choose (n + a + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ)) *
      ((Nat.choose (n + a + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) /
        (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ)) := by
    rw [div_mul_div_cancel₀ (ne_of_gt hch_a_pos)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hS_sandwich n).2) (le_of_lt hch_pos)
  have hlo_bd := hN₁ n hN₁n
  have hhi1_bd := hN₁ (n + a) (by omega)
  have hhi2_bd := hN₂ n hN₂n
  have hlo_gt : dQ - ε < (Module.finrank K (M_part n) : ℚ) /
      (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) := by
    have := (abs_lt.mp (lt_of_lt_of_le hlo_bd (min_le_left _ _))).1
    linarith
  set u : ℚ := (Module.finrank K (M_part (n + a)) : ℚ) /
    (Nat.choose (n + a + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ)
  set v : ℚ := (Nat.choose (n + a + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ) /
    (Nat.choose (n + (Fintype.card σ - 1)) (Fintype.card σ - 1) : ℚ)
  have hu_nn : 0 ≤ u := by positivity
  have hu_le1 : u < dQ + 1 := by
    have := (abs_lt.mp (lt_of_lt_of_le hhi1_bd (min_le_right _ _))).2
    linarith
  have hu_le2 : u - dQ < ε / 2 := (abs_lt.mp (lt_of_lt_of_le hhi1_bd (min_le_left _ _))).2
  have hv_le : v - 1 < ε / (2 * (dQ + 1)) := (abs_lt.mp hhi2_bd).2
  have hhi_lt : u * v < dQ + ε := by
    have hmul : u * (v - 1) < (dQ + 1) * (ε / (2 * (dQ + 1))) := by
      by_cases hv1 : v - 1 ≤ 0
      · have h1 : u * (v - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu_nn hv1
        have h2 : 0 < (dQ + 1) * (ε / (2 * (dQ + 1))) := by positivity
        linarith
      · push Not at hv1
        nlinarith
    have hsimp : (dQ + 1) * (ε / (2 * (dQ + 1))) = ε / 2 := by
      have hdp : dQ + 1 ≠ 0 := by positivity
      field_simp [hdp]
    rw [hsimp] at hmul
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Characteristic-2 helper: `(a + b)^2 = a^2 + b^2`. -/
private theorem char2_add_sq {S : Type} [CommRing S] [CharP S 2] (a b : S) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, mul_comm b a, add_assoc,
    ← add_assoc (a * b), CharTwo.add_self_eq_zero, zero_add]

/-- The subring of squares `S² ⊆ S` in a characteristic-2 integral domain `S`. -/
def sqSubring (S : Type) [CommRing S] [CharP S 2] : Subring S where
  carrier := {y | ∃ s : S, s ^ 2 = y}
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by ring⟩
  one_mem' := ⟨1, one_pow 2⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, char2_add_sq a b⟩
  zero_mem' := ⟨0, zero_pow (by decide)⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, by rw [CharTwo.neg_eq]⟩

/-- Over a characteristic-2 integral domain `S`, squaring `s ↦ s^2` is a ring isomorphism
`S ≃+* sqSubring S`. -/
def frobSqEquiv (S : Type) [CommRing S] [IsDomain S] [CharP S 2] : S ≃+* sqSubring S :=
  RingEquiv.ofBijective
    ({ toFun := fun s => ⟨s ^ 2, ⟨s, rfl⟩⟩
       map_one' := Subtype.ext (one_pow 2)
       map_mul' := fun a b => Subtype.ext (mul_pow a b 2)
       map_zero' := Subtype.ext (zero_pow (by decide))
       map_add' := fun a b => Subtype.ext (char2_add_sq a b) } : S →+* sqSubring S)
    ⟨fun a b hab => by
      have h1 : a ^ 2 = b ^ 2 := congrArg Subtype.val hab
      have h2 : (a + b) ^ 2 = 0 := by
        rw [char2_add_sq, h1, CharTwo.add_self_eq_zero]
      have h3 : a + b = 0 := eq_zero_of_pow_eq_zero h2
      have h4 : a = -b := eq_neg_of_add_eq_zero_left h3
      rwa [CharTwo.neg_eq] at h4,
     fun ⟨_, s, rfl⟩ => ⟨s, rfl⟩⟩

/-- Helper: a ring isomorphism between field extensions preserves field extension degree! -/
theorem finrank_eq_of_ringEquiv {F₁ E₁ F₂ E₂ : Type}
    [Field F₁] [Field E₁] [Algebra F₁ E₁]
    [Field F₂] [Field E₂] [Algebra F₂ E₂]
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (hcompat : ∀ c : F₁, eE (algebraMap F₁ E₁ c) = algebraMap F₂ E₂ (eF c)) :
    Module.finrank F₁ E₁ = Module.finrank F₂ E₂ := by
  have hsmul : ∀ (c : F₁) (x : E₁), eE (c • x) = eF c • eE x := fun c x => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcompat]
  have hsmul_symm : ∀ (c : F₂) (y : E₂), eE.symm (c • y) = eF.symm c • eE.symm y := fun c y => by
    apply eE.injective
    rw [eE.apply_symm_apply, hsmul, eF.apply_symm_apply, eE.apply_symm_apply]
  let b₁ := Module.Basis.ofVectorSpace F₁ E₁
  let v : Module.Basis.ofVectorSpaceIndex F₁ E₁ → E₂ := fun i => eE (b₁ i)
  have hli : LinearIndependent F₂ v := by
    rw [linearIndependent_iff']
    intro S c hc i hi
    have h1 : ∑ j ∈ S, eF.symm (c j) • b₁ j = 0 := by
      have h0 := congrArg eE.symm hc
      rw [map_zero, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsmul_symm, eE.symm_apply_apply]
    have h0 := linearIndependent_iff'.mp b₁.linearIndependent S (fun j => eF.symm (c j)) h1 i hi
    apply eF.symm.injective
    rwa [map_zero]
  have hsp : Submodule.span F₂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hlin := b₁.linearCombination_repr (eE.symm y)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    have hy : y = ∑ i ∈ (b₁.repr (eE.symm y)).support, eF (b₁.repr (eE.symm y) i) • v i := by
      have h0 := congrArg eE hlin
      rw [eE.apply_symm_apply, map_sum] at h0
      conv_lhs => rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsmul]
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₂ := Module.Basis.mk hli hsp.ge
  rw [Module.finrank, Module.finrank, ← b₁.mk_eq_rank'', ← b₂.mk_eq_rank'']

/-- **Frobenius Invariance of Generic Rank & Evaluation at 1 (`h_Z(1) = [Frac A_Z : Frac S²] * deg Z`)**:
Given an orbit-algebra sandwich `S² ⊆ R ⊆ S` (`ι : R ↪ S` graded, containing `S²`) over
algebraically closed char-2 `K`, with linear Noether normalization `ℓ : σ → S` (`ℓ_i ∈ S_1`)
and squares `x_i ∈ R` (`ι (x_i) = (ℓ_i)^2`) admitting a `FreeBasis K HR 2 w x g`, we have:
- `HasConeDegree GS (Fintype.card σ) d_cone`,
- `R` is free of rank `(numPoly w).eval 1` over `K[x₁, …, x_m]`,
- `(numPoly w).eval 1 = [Frac R : Frac S²] * d_cone`. -/
theorem eval_one_eq_field_degree_mul_coneDegree
    {σ B K S R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing S] [Algebra K S] [IsDomain S]
    [CommRing R] [Algebra K R] [IsDomain R]
    [Fintype σ] [Fintype B]
    {HS : ℤ → S → Prop} {HR : ℤ → R → Prop}
    (GS : Grading (algebraMap K S) HS) (hcS : Connected K HS)
    (ι : R →ₐ[K] S) (hι_inj : Function.Injective ι)
    (hsq_mem : ∀ s : S, ∃ a : R, ι a = s ^ 2)
    {ℓ : σ → S} (hℓ : Normalize.Normalized (GS.part 1) ℓ)
    {x : σ → R} (hx : ∀ i, ι (x i) = (ℓ i) ^ 2)
    (hx_sys : System K HR 2 x)
    {w : B → ℕ} {g : B → R} (FB : FreeBasis K HR 2 w x g) :
    let : CharP S 2 := CharP.of_ringHom_of_ne_zero (algebraMap K S) 2 (by decide)
    let jSq : sqSubring S →+* R :=
      { toFun := fun y => (hsq_mem y.property.choose).choose
        map_one' := hι_inj (by
          rw [(hsq_mem _).choose_spec, (1 : sqSubring S).property.choose_spec, map_one]; rfl)
        map_mul' := fun y₁ y₂ => hι_inj (by
          rw [map_mul, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
            y₁.property.choose_spec, y₂.property.choose_spec, (y₁ * y₂).property.choose_spec]
          rfl)
        map_zero' := hι_inj (by
          rw [(hsq_mem _).choose_spec, (0 : sqSubring S).property.choose_spec, map_zero]; rfl)
        map_add' := fun y₁ y₂ => hι_inj (by
          rw [map_add, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
            y₁.property.choose_spec, y₂.property.choose_spec, (y₁ + y₂).property.choose_spec]
          rfl) }
    have hjSq_inj : Function.Injective jSq := fun y₁ y₂ h => Subtype.ext (by
      have h1 := congrArg ι h
      change ι (hsq_mem y₁.property.choose).choose = ι (hsq_mem y₂.property.choose).choose at h1
      rwa [(hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
        y₁.property.choose_spec, y₂.property.choose_spec] at h1)
    letI : Algebra (FractionRing (sqSubring S)) (FractionRing R) := (fracMap jSq hjSq_inj).toAlgebra
    ∃ d_cone : ℕ,
      HasConeDegree GS (Fintype.card σ) d_cone ∧
      (numPoly w).eval 1 =
        Module.finrank (FractionRing (sqSubring S)) (FractionRing R) * d_cone := by
  classical
  let : CharP S 2 := CharP.of_ringHom_of_ne_zero (algebraMap K S) 2 (by decide)
  let jSq : sqSubring S →+* R :=
    { toFun := fun y => (hsq_mem y.property.choose).choose
      map_one' := hι_inj (by
        rw [(hsq_mem _).choose_spec, (1 : sqSubring S).property.choose_spec, map_one]; rfl)
      map_mul' := fun y₁ y₂ => hι_inj (by
        rw [map_mul, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
          y₁.property.choose_spec, y₂.property.choose_spec, (y₁ * y₂).property.choose_spec]
        rfl)
      map_zero' := hι_inj (by
        rw [(hsq_mem _).choose_spec, (0 : sqSubring S).property.choose_spec, map_zero]; rfl)
      map_add' := fun y₁ y₂ => hι_inj (by
        rw [map_add, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec, (hsq_mem _).choose_spec,
          y₁.property.choose_spec, y₂.property.choose_spec, (y₁ + y₂).property.choose_spec]
        rfl) }
  have hjSq_ι : ∀ y : sqSubring S, ι (jSq y) = y.val := fun y => by
    change ι (hsq_mem y.property.choose).choose = y.val
    rw [(hsq_mem _).choose_spec, y.property.choose_spec]
  have hjSq_inj : Function.Injective jSq := fun y₁ y₂ h => Subtype.ext (by
    rw [← hjSq_ι y₁, ← hjSq_ι y₂, h])
  let P := MvPolynomial σ K
  let φ₁ : P →+* S := (aeval (R := K) ℓ).toRingHom
  have hφ₁_inj : Function.Injective φ₁ := hℓ.2.1
  let φ₂ : P →+* R := (aeval (R := K) x).toRingHom
  have hφ₂_inj : Function.Injective φ₂ := hx_sys.injective
  have hK_surj : Function.Surjective (fun c : K => c ^ 2) := fun c =>
    IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  let frobK : K ≃+* K :=
    RingEquiv.ofBijective
      ({ toFun := fun c => c ^ 2
         map_one' := one_pow 2
         map_mul' := fun a b => mul_pow a b 2
         map_zero' := zero_pow (by decide)
         map_add' := fun a b => char2_add_sq a b } : K →+* K)
      ⟨fun a b h => by
        change a ^ 2 = b ^ 2 at h
        have h2 : (a + b) ^ 2 = 0 := by rw [char2_add_sq, h, CharTwo.add_self_eq_zero]
        have h3 : a = -b := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero h2)
        rwa [CharTwo.neg_eq] at h3,
       hK_surj⟩
  let frobP : P ≃+* P := MvPolynomial.mapEquiv σ frobK
  let ψ : P →+* sqSubring S := ((frobSqEquiv S).toRingHom.comp φ₁).comp frobP.symm.toRingHom
  have hψ_inj : Function.Injective ψ :=
    (frobSqEquiv S).injective.comp (hφ₁_inj.comp frobP.symm.injective)
  have hjψ : jSq.comp ψ = φ₂ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      apply hι_inj
      rw [RingHom.comp_apply, hjSq_ι]
      change (φ₁ (frobP.symm (MvPolynomial.C c))) ^ 2 = ι (φ₂ (MvPolynomial.C c))
      have h1 : frobP.symm (MvPolynomial.C c) = MvPolynomial.C (frobK.symm c) := by
        apply frobP.injective
        rw [frobP.apply_symm_apply]
        change MvPolynomial.C c = MvPolynomial.map frobK.toRingHom (MvPolynomial.C (frobK.symm c))
        rw [MvPolynomial.map_C]
        exact congrArg MvPolynomial.C (frobK.apply_symm_apply c).symm
      rw [h1]
      change (aeval (R := K) ℓ (MvPolynomial.C (frobK.symm c))) ^ 2 = ι (aeval (R := K) x (MvPolynomial.C c))
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← map_pow, AlgHom.commutes]
      have hsq : (frobK.symm c) ^ 2 = c := frobK.apply_symm_apply c
      rw [hsq]
    · intro i
      apply hι_inj
      rw [RingHom.comp_apply, hjSq_ι]
      change (φ₁ (frobP.symm (MvPolynomial.X i))) ^ 2 = ι (φ₂ (MvPolynomial.X i))
      have h1 : frobP.symm (MvPolynomial.X i) = MvPolynomial.X i := by
        apply frobP.injective
        rw [frobP.apply_symm_apply]
        change MvPolynomial.X i = MvPolynomial.map frobK.toRingHom (MvPolynomial.X i)
        rw [MvPolynomial.map_X]
      rw [h1]
      change (aeval (R := K) ℓ (MvPolynomial.X i)) ^ 2 = ι (aeval (R := K) x (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, hx i]
  let algFP_FS : Algebra (FractionRing P) (FractionRing S) := (fracMap φ₁ hφ₁_inj).toAlgebra
  let algFP_FS2 : Algebra (FractionRing P) (FractionRing (sqSubring S)) := (fracMap ψ hψ_inj).toAlgebra
  let algFS2_FR : Algebra (FractionRing (sqSubring S)) (FractionRing R) := (fracMap jSq hjSq_inj).toAlgebra
  let algFP_FR : Algebra (FractionRing P) (FractionRing R) := (fracMap φ₂ hφ₂_inj).toAlgebra
  have htower : IsScalarTower (FractionRing P) (FractionRing (sqSubring S)) (FractionRing R) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := P) z
      change fracMap φ₂ hφ₂_inj (algebraMap P (FractionRing P) a / algebraMap P (FractionRing P) b) =
        fracMap jSq hjSq_inj (fracMap ψ hψ_inj (algebraMap P (FractionRing P) a / algebraMap P (FractionRing P) b))
      simp only [map_div₀, fracMap_algebraMap, ← hjψ, RingHom.comp_apply]
  let d_cone : ℕ := Module.finrank (FractionRing P) (FractionRing S)
  have hdeg : HasConeDegree GS (Fintype.card σ) d_cone :=
    hasConeDegree_eq_frac_finrank GS hcS hℓ
  have hFS2_eq : Module.finrank (FractionRing P) (FractionRing (sqSubring S)) = d_cone := by
    let eP : FractionRing P ≃+* FractionRing P :=
      IsLocalization.ringEquivOfRingEquiv (FractionRing P) (FractionRing P) frobP
        (by
          ext p
          simp only [Submonoid.mem_map]
          constructor
          · rintro ⟨q, hq, rfl⟩
            rw [mem_nonZeroDivisors_iff_ne_zero] at hq ⊢
            intro h0
            exact hq (frobP.injective (h0.trans (map_zero frobP).symm))
          · intro hp
            refine ⟨frobP.symm p, ?_, frobP.apply_symm_apply p⟩
            rw [mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
            intro h0
            exact hp (frobP.symm.injective (h0.trans (map_zero frobP.symm).symm)))
    let eS : FractionRing S ≃+* FractionRing (sqSubring S) :=
      IsLocalization.ringEquivOfRingEquiv (FractionRing S) (FractionRing (sqSubring S)) (frobSqEquiv S)
        (by
          ext y
          simp only [Submonoid.mem_map]
          constructor
          · rintro ⟨s, hs, rfl⟩
            rw [mem_nonZeroDivisors_iff_ne_zero] at hs ⊢
            intro h0
            exact hs ((frobSqEquiv S).injective (h0.trans (map_zero (frobSqEquiv S)).symm))
          · intro hy
            refine ⟨(frobSqEquiv S).symm y, ?_, (frobSqEquiv S).apply_symm_apply y⟩
            rw [mem_nonZeroDivisors_iff_ne_zero] at hy ⊢
            intro h0
            exact hy ((frobSqEquiv S).symm.injective (h0.trans (map_zero (frobSqEquiv S).symm).symm)))
    have hcompat : ∀ z : FractionRing P,
        eS (algebraMap (FractionRing P) (FractionRing S) z) =
          algebraMap (FractionRing P) (FractionRing (sqSubring S)) (eP z) := by
      intro z
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := P) z
      change eS (fracMap φ₁ hφ₁_inj (algebraMap P (FractionRing P) a / algebraMap P (FractionRing P) b)) =
        fracMap ψ hψ_inj (eP (algebraMap P (FractionRing P) a / algebraMap P (FractionRing P) b))
      simp only [map_div₀, fracMap_algebraMap]
      have hstep : ∀ p : P,
          eS (algebraMap S (FractionRing S) (φ₁ p)) =
            fracMap ψ hψ_inj (eP (algebraMap P (FractionRing P) p)) := fun p => by
        rw [IsLocalization.ringEquivOfRingEquiv_eq, IsLocalization.ringEquivOfRingEquiv_eq,
          fracMap_algebraMap]
        congr 1
        change (frobSqEquiv S) (φ₁ p) = (frobSqEquiv S) (φ₁ (frobP.symm (frobP p)))
        rw [frobP.symm_apply_apply]
      rw [hstep a, hstep b]
    exact (finrank_eq_of_ringEquiv eP eS hcompat).symm
  have hFR_eq : Module.finrank (FractionRing P) (FractionRing R) = (numPoly w).eval 1 := by
    rw [numPoly_eval_one]
    exact frac_finrank_of_moduleBasis φ₂ hφ₂_inj hx_sys.finite (FB.moduleBasis)
  have hmul := Module.finrank_mul_finrank (FractionRing P) (FractionRing (sqSubring S)) (FractionRing R)
  refine ⟨d_cone, hdeg, ?_⟩
  rw [← hFR_eq, ← hmul, hFS2_eq, mul_comm]

end ConeDegreeAndEvalOne

/-! ## Section 5: Castelnuovo–Mumford Regularity from Local Cohomology & Canonical Shift -/

section CastelnuovoMumfordRegularity

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

/-- **Castelnuovo–Mumford Regularity**:
Suppose a positively graded `K`-algebra `U = G.indexed` (`U.space 0` nontrivial,
`U.space q = ⊥` for `q < 0`) has:
- local cohomology concentrated in cohomological degree `m` (`H^p_m(R) = 0` for `p ≠ m`),
- canonical module generated by a single element `e : Omega U m a` (`Generates e`).
Then:
1. Every nonzero `H^p_m(R)_q` has `p = m` and `q ≤ -a` (hence `p + q ≤ m - a`),
2. `H^m_m(R)_{-a}` IS nontrivial (attaining `p + q = m - a`),
so `reg(R) = max {p + q : H^p_m(R)_q ≠ 0} = m - a` (in particular `reg(H_G) = 0` when `a = m = D`). -/
theorem regularity_of_canonical [Nontrivial R]
    {H : ℤ → R → Prop} (G : Grading (algebraMap K R) H)
    {m : ℕ} {a : ℤ}
    (hconc : ∀ p : ℕ, p ≠ m → ∀ q : ℤ, Subsingleton (Canonical.LocalCohomology G.indexed p q))
    (hcan : ∃ e : Canonical.Omega G.indexed m a, Canonical.Generates e) :
    (∀ (p : ℕ) (q : ℤ), Nontrivial (Canonical.LocalCohomology G.indexed p q) →
      p = m ∧ q ≤ -a ∧ (p : ℤ) + q ≤ (m : ℤ) - a) ∧
    Nontrivial (Canonical.LocalCohomology G.indexed m (-a)) := by
  obtain ⟨e, he⟩ := hcan
  constructor
  · intro p q hnt
    have hpm : p = m := by
      by_contra hne
      have := hconc p hne q
      exact not_subsingleton_iff_nontrivial.mpr hnt inferInstance
    subst hpm
    have hq_le : q ≤ -a := by
      by_contra hgt
      push Not at hgt
      let i : ℤ := -(q + a)
      have hi_neg : i < 0 := by omega
      have hbi := he i
      have hsub_space : Subsingleton (G.indexed.space i) := by
        refine ⟨fun x y => Subtype.ext ?_⟩
        rw [G.positive hi_neg x.property, G.positive hi_neg y.property]
      have hsub_dual : Subsingleton (Canonical.Omega G.indexed p (i + a)) :=
        hbi.surjective.subsingleton
      have hia : -(i + a) = q := by omega
      have hsub_dual' : Subsingleton (Module.Dual K (Canonical.LocalCohomology G.indexed p q)) := by
        rw [← hia]
        exact hsub_dual
      obtain ⟨u, v, huv⟩ := hnt
      have hnz : u - v ≠ 0 := sub_ne_zero.mpr huv
      let bV := Module.Basis.ofVectorSpace K (Canonical.LocalCohomology G.indexed p q)
      have hrep_ne : bV.repr (u - v) ≠ 0 := fun h0 =>
        hnz (bV.repr.injective (by rwa [map_zero]))
      obtain ⟨idx, hidx⟩ : ∃ idx, bV.repr (u - v) idx ≠ 0 := by
        by_contra! hall
        exact hrep_ne (Finsupp.ext hall)
      let f : Module.Dual K (Canonical.LocalCohomology G.indexed p q) := bV.coord idx
      have hf0 : f = 0 := Subsingleton.elim f 0
      exact hidx (by change f (u - v) = 0; rw [hf0]; rfl)
    exact ⟨rfl, hq_le, by omega⟩
  · -- `G.indexed.space 0` is nontrivial (contains `1 ≠ 0`), and `he 0` maps it bijectively onto `Dual(H^m_m(R)_{-a})`.
    have hbi0 := he 0
    have h1mem : (1 : R) ∈ G.indexed.space 0 := G.indexed.one
    have h1ne : (⟨1, h1mem⟩ : G.indexed.space 0) ≠ 0 := fun h =>
      one_ne_zero (congrArg Subtype.val h)
    have hdual_ne : Canonical.omegaMul (⟨1, h1mem⟩ : G.indexed.space 0) e ≠
        Canonical.omegaMul (0 : G.indexed.space 0) e :=
      fun h => h1ne (hbi0.injective h)
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hsub_dual : Subsingleton (Canonical.Omega G.indexed m (0 + a)) := by
      have h0a : -(0 + a) = -a := by omega
      change Subsingleton (Module.Dual K (Canonical.LocalCohomology G.indexed m (-(0 + a))))
      rw [h0a]
      exact ⟨fun f g => LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
    exact hdual_ne (Subsingleton.elim _ _)

end CastelnuovoMumfordRegularity

end CharTwo.Extension2C.PoincareAlgebra

