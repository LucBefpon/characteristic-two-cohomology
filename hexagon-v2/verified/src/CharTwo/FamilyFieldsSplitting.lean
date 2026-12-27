import CharTwo.StrongModule
import CharTwo.ScalarExtension
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The splitting condition (very strong `F`-regularity) and arbitrary-field descent

Following Section 11 (`family.tex` lines 100–106 and 184–195), a commutative ring
`R` of characteristic two satisfies `SplittingDomain R` if it is a domain and for
every nonzero `c : R` there exist `e > 0` and an `R`-linear map `F_*^e R →ₗ[R] R`
sending `F_*^e c` to `1`. Unlike `StronglyFRegular`, this condition does not
assume `F`-finiteness, so it applies over arbitrary (including imperfect) fields
of characteristic two, and agrees with `StronglyFRegular` whenever `R` is `F`-finite.

We also prove:
1. Every `SplittingDomain` is integrally closed (normal).
2. Descent of `SplittingDomain` along any field extension `L / K` via the explicit
   three-map composite `F_*^e R → F_*^e (L ⊗_K R) → L ⊗_K R → R` induced by any
   `K`-linear retraction `ℓ : L →ₗ[K] K` with `ℓ 1 = 1`.
-/
namespace CharTwo.FamilyFields
noncomputable section
open Vertex Vertex.FRegular
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- The splitting condition ("very strong `F`-regularity") on a characteristic-two domain,
without assuming `F`-finiteness (`family.tex` lines 100–106). -/
structure SplittingDomain (R : Type) [CommRing R] : Prop where
  domain : IsDomain R
  char : CharP R 2
  splits :
    letI := char
    ∀ c : R, c ≠ 0 → ∃ e : ℕ, 0 < e ∧ ∃ φ : Push R e →ₗ[R] R, φ (Push.put e c) = 1

section Basic
variable {R S : Type} [CommRing R] [CommRing S]

theorem SplittingDomain.strong (h : SplittingDomain R) : Strong R := by
  let := h.char
  intro c hc
  obtain ⟨e, _, φ, hφ⟩ := h.splits c hc
  exact ⟨e, φ.toAddMonoidHom.comp (Push.put e).toAddMonoidHom,
    fun a b => φ.map_smul a (Push.put e b), hφ⟩

theorem SplittingDomain.of_strong [IsDomain R] [CharP R 2] (h : Strong R) :
    SplittingDomain R := by
  refine ⟨inferInstance, inferInstance, fun c hc => ?_⟩
  obtain ⟨e, f, hp, hl, hf⟩ := h.positive c hc
  exact ⟨e, hp, Push.split hl, hf⟩

theorem SplittingDomain.of_stronglyFRegular (h : StronglyFRegular R) :
    SplittingDomain R :=
  ⟨h.domain, h.char, h.splits⟩

theorem stronglyFRegular_iff_splittingDomain [CharP R 2] :
    StronglyFRegular R ↔ SplittingDomain R ∧ ∀ e : ℕ, Module.Finite R (Push R e) := by
  constructor
  · intro h
    have hc : h.char = ‹CharP R 2› := Subsingleton.elim _ _
    refine ⟨SplittingDomain.of_stronglyFRegular h, fun e => ?_⟩
    simpa only [hc] using h.finite e
  · rintro ⟨h, hf⟩
    have hc : h.char = ‹CharP R 2› := Subsingleton.elim _ _
    refine ⟨h.domain, ‹CharP R 2›, hf, fun c hc0 => ?_⟩
    simpa only [hc] using h.splits c hc0

theorem SplittingDomain.of_equiv (e : S ≃+* R) (h : SplittingDomain R) :
    SplittingDomain S := by
  let := h.domain
  let := h.char
  let : IsDomain S := Function.Injective.isDomain e.toRingHom e.injective
  let : CharP S 2 := CharP.of_ringHom_of_ne_zero e.symm.toRingHom 2 (by decide)
  exact SplittingDomain.of_strong (Strong.of_equiv e h.strong)

/-- Any characteristic-two domain with Frobenius splittings is integrally closed. -/
theorem strong_isIntegrallyClosed [IsDomain R] [CharP R 2] (hs : Strong R) :
    IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective R x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hιb : ι b ≠ 0 := (map_ne_zero_iff ι hι).mpr hb0
  obtain ⟨p, hpm, hp0⟩ := hx
  let d := p.natDegree
  have hpow : ∀ n : ℕ, ∃ r : R, ι (b ^ d) * x ^ n = ι r := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hnd : n < d
      · refine ⟨b ^ (d - n) * a ^ n, ?_⟩
        rw [← hdiv, div_pow, map_mul, map_pow, map_pow, map_pow]
        change ι b ^ d * (ι a ^ n / ι b ^ n) = ι b ^ (d - n) * ι a ^ n
        rw [← mul_div_assoc, div_eq_iff (pow_ne_zero n hιb), mul_right_comm, ← pow_add,
          Nat.sub_add_cancel (le_of_lt hnd)]
      · have hnd' : d ≤ n := Nat.le_of_not_lt hnd
        have hsum : x ^ d = - ∑ i ∈ Finset.range d, ι (p.coeff i) * x ^ i := by
          have hae := hp0
          rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hpm.coeff_natDegree,
            map_one, one_mul] at hae
          exact eq_neg_of_add_eq_zero_right hae
        have hlt : ∀ i ∈ Finset.range d, n - d + i < n := fun i hi => by
          rw [Finset.mem_range] at hi; omega
        choose r hr using fun i (hi : i ∈ Finset.range d) => ih (n - d + i) (hlt i hi)
        refine ⟨- ∑ i ∈ Finset.range d,
            if hi : i ∈ Finset.range d then p.coeff i * r i hi else 0, ?_⟩
        rw [map_neg, map_sum, ← Nat.sub_add_cancel hnd', pow_add, hsum, mul_neg, mul_neg,
          Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [dite_eq_left hi, map_mul, ← hr i hi, pow_add]
        ring
  have hc0 : b ^ d ≠ 0 := pow_ne_zero d hb0
  obtain ⟨e, f, hf, hfc⟩ := hs (b ^ d) hc0
  obtain ⟨r, hr⟩ := hpow (2 ^ e)
  have hmul : a ^ (2 ^ e) * b ^ d = b ^ (2 ^ e) * r := by
    apply hι
    rw [map_mul, map_mul, ← hr, ← hdiv, div_pow, map_pow, map_pow, map_pow]
    change ι a ^ 2 ^ e * ι b ^ d = ι b ^ 2 ^ e * (ι b ^ d * (ι a ^ 2 ^ e / ι b ^ 2 ^ e))
    rw [mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ hιb), mul_comm]
  have hf_eq := congrArg f hmul
  rw [hf, hf, hfc, mul_one] at hf_eq
  refine ⟨f r, ?_⟩
  rw [← hdiv, eq_div_iff hιb, ← map_mul, mul_comm (f r), ← hf_eq]

theorem SplittingDomain.isIntegrallyClosed (h : SplittingDomain R) :
    IsIntegrallyClosed R := by
  let := h.domain
  let := h.char
  exact strong_isIntegrallyClosed h.strong

end Basic

section Descent
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]

theorem slice_includeRight_mul (ℓ : L →ₗ[K] K) (x : R) (y : L ⊗[K] R) :
    slice ℓ (((1 : L) ⊗ₜ[K] x) * y) = x * slice ℓ y := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [mul_add, map_add, map_add, mul_add, hy, hz]
  | tmul c r =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, slice_tmul, slice_tmul, mul_smul_comm]

theorem slice_includeRight (ℓ : L →ₗ[K] K) (hℓ : ℓ 1 = 1) (x : R) :
    slice ℓ ((1 : L) ⊗ₜ[K] x) = x := by
  rw [slice_tmul, hℓ, one_smul]

theorem includeRight_injective (K L R : Type) [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] :
    Function.Injective (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)) := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  exact Function.LeftInverse.injective (g := slice ℓ) (slice_includeRight ℓ hℓ)

/-- Explicit three-map composite `F_*^e R → F_*^e (L ⊗_K R) → L ⊗_K R → R`
descending a Frobenius splitting along a `K`-linear retraction `ℓ : L →ₗ[K] K`
(`family.tex` lines 188–195). -/
def descendSplit [CharP R 2] [CharP (L ⊗[K] R) 2] (ℓ : L →ₗ[K] K) {e : ℕ}
    (φ : Push (L ⊗[K] R) e →ₗ[L ⊗[K] R] L ⊗[K] R) : Push R e →ₗ[R] R where
  toFun x := slice ℓ (φ (Push.put e ((1 : L) ⊗ₜ[K] (Push.put e).symm x)))
  map_add' x y := by
    rw [map_add, TensorProduct.tmul_add, map_add, map_add, map_add]
  map_smul' r x := by
    change slice ℓ (φ (Push.put e ((1 : L) ⊗ₜ[K] (r ^ 2 ^ e * (Push.put e).symm x)))) =
      r * slice ℓ (φ (Push.put e ((1 : L) ⊗ₜ[K] (Push.put e).symm x)))
    have hmul : (1 : L) ⊗ₜ[K] (r ^ 2 ^ e * (Push.put e).symm x) =
        ((1 : L) ⊗ₜ[K] r) ^ 2 ^ e * ((1 : L) ⊗ₜ[K] (Push.put e).symm x) := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hmul, ← Push.smul_put, φ.map_smul, smul_eq_mul, slice_includeRight_mul]

theorem descendSplit_apply [CharP R 2] [CharP (L ⊗[K] R) 2] (ℓ : L →ₗ[K] K) {e : ℕ}
    (φ : Push (L ⊗[K] R) e →ₗ[L ⊗[K] R] L ⊗[K] R) (c : R) :
    descendSplit ℓ φ (Push.put e c) = slice ℓ (φ (Push.put e ((1 : L) ⊗ₜ[K] c))) := rfl

/-- Splitting descent using an explicit `K`-linear retraction `ℓ : L →ₗ[K] K` with `ℓ 1 = 1`
(`family.tex` lines 184–195). Preserves the exact positive exponent `e > 0`. -/
theorem SplittingDomain.descend_of_retraction (ℓ : L →ₗ[K] K) (hℓ : ℓ 1 = 1)
    (h : SplittingDomain (L ⊗[K] R)) : SplittingDomain R := by
  let := h.domain
  let := h.char
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)) :=
    Function.LeftInverse.injective (g := slice ℓ) (slice_includeRight ℓ hℓ)
  let : IsDomain R := Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom hinj
  let : CharP R 2 := ⟨fun n => by
    rw [← map_eq_zero_iff
      (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom hinj,
      map_natCast, CharP.cast_eq_zero_iff (L ⊗[K] R) 2]⟩
  refine ⟨inferInstance, inferInstance, fun c hc => ?_⟩
  have hc' : (1 : L) ⊗ₜ[K] c ≠ 0 := by
    intro hz
    exact hc (hinj (hz.trans (map_zero _).symm))
  obtain ⟨e, he, φ, hφ⟩ := h.splits ((1 : L) ⊗ₜ[K] c) hc'
  refine ⟨e, he, descendSplit ℓ φ, ?_⟩
  rw [descendSplit_apply, hφ]
  exact slice_includeRight ℓ hℓ 1

/-- Splitting descent along any field extension `L / K` and `L`-algebra equivalence
`L ⊗[K] R ≃ₐ[L] S`. -/
theorem SplittingDomain.descend {S : Type} [CommRing S] [Algebra L S]
    (h : SplittingDomain S) (e : L ⊗[K] R ≃ₐ[L] S) : SplittingDomain R := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  exact SplittingDomain.descend_of_retraction ℓ hℓ (h.of_equiv e.toRingEquiv)

/-- Splitting descent along any `Scalar.Extends K L i`. -/
theorem SplittingDomain.descend_extends {S : Type} [CommRing S] [Algebra L S]
    {i : R →+* S} (hi : Scalar.Extends K L i) (h : SplittingDomain S) :
    SplittingDomain R :=
  h.descend hi.equiv

end Descent

end
end CharTwo.FamilyFields
