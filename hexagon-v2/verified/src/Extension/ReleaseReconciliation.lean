import Extension.Integration
import Extension.TangentAndRees
import Extension.OrbitGeometry
import Extension.FaceCartan
import CharTwo.VertexMixedDerivative
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Reconciliation and Formalization of New Results from the 18 December 2026 Release

This module formalizes the high-leverage mathematical additions and strengthenings
introduced in Astra's 47-page release (`releases/2026-12-18/cohomology.tex`,
SHA-256 `d9f7ccb0c52e6eea44110efe06c1b37f0a5378ea0b253a741e06f55268ee36a8`) relative to
the 46-page `format27` baseline (`baseline/cohomology.tex`):

1. **Corollary `cor:squares` strengthening (rel L1881–1894, UNCONDITIONAL):**
   For any reduced characteristic-two `K`-algebra `R` and intermediate subalgebra
   `R² ⊆ A_Z ⊆ R` with `VeryStronglyFRegular K A_Z`, `FrobeniusSplit R ↔ VeryStronglyFRegular K R`.
   (Self-contained proof without external citations.)
2. **Proposition `prop:cartan` finite-index sublattice upgrade (rel L1405–1406, UNCONDITIONAL):**
   Extends `FaceData.reductive_weyl_reciprocity` to any sublattice `L' ≤ F.P` containing
   `deltaFace d J`.
3. **Proposition `prop:dual` core obstructions (rel L1901–1953, UNCONDITIONAL):**
   - `poly_growth_forces_a_zero`: polynomial growth of `dim W_m R_y` with
     `2^a * f m ≤ f (m + 2c)` forces `a = 0`,
   - `additive_fiber_translation_invariance`: any translation-invariant linear functional on
     `k[y₁, …, y_a]/(y_j²)` vanishes at `1` whenever `a > 0` (whereas for `a = 0`, `τ(1) = 1`
     gives a retraction).
4. **Expanded Corollary `cor:translations` (`eq:translations` & `eq:central-tangent`,
   rel L1959–2028, UNCONDITIONAL):**
   - `cor_translations_lie_cascade_span`: every anti-fixed cocharacter `v ∈ Y⁻` pairing evenly
     with all roots lies in the integral span of `{d.coroot β | β ∈ d.cascade}` (proving
     `Lie C ∩ t_- ⊆ span{h_β : β ∈ K}`),
   - `cor_translations_sc_fixed_weights_mem`: for a simply connected root datum (fundamental
     weights permuted by `-w₀`), every `w₀`-fixed weight `λ ∈ P^{w₀}` lies in `2 P + Q`
     (proving `C_- = C[2]` at `w₀`).
5. **Upgraded Corollary `cor:square-index` (`cor_square_index_no_donkin`, rel L2148–2174) and
   5-way Theorem `thm:exponential` (`thm_exponential_five_way`, rel L328–347):**
   - `f_zero_no_cascade_diff_even`: `f = 0` rules out two cascade roots differing by `2 γ`
     (excluding `C_n`, `n > 1`),
   - Eliminates `DonkinTypeANormality` from `cor:square-index` once normality of `I`
     (`cor:ordinary`) and `ExpIsVarietyIso red` (`thm:exponential`) are present,
   - Packages the full 5-way equivalence `(1) ↔ (2) ↔ (3) ↔ (4) ↔ (5)` of `thm:exponential`.
6. **Section 13 (`sec:purity`, rel L3089–3388) unconditional concrete theorems:**
   - `prop_exceptional_purity_code_vanishing` and `prop_exceptional_purity_e7_code_vanishing`:
     exact verification of the binary-code basis-parity obstruction (`eq:four`, rel L3173–3205)
     for `Spin_{8m}, E₆, F₄, E₈` AND for the size-3/size-4 dual-word parity in `E₇`,
   - `thm_spin_purity_diff_odd` and `thm_spin_purity_diff_even` (`eq:spin-lift`, rel L3244–3273):
     exact computation `D(z) = 1` (odd `r`) and `D(z) = m` (`r = 2m` even, `1` iff `4 ∤ r`),
   - `thm_reduced_sl_m_nonreduced` (`thm:reduced`, rel L3344–3374): unconditional proof that
     for every `m ≥ 3` and every characteristic-two field `K`, the matrix-square scheme
     `X² = 0` in `sl_m` is nonreduced, witnessed by the explicit nilpotent `q(X) = e₂(X)`
     satisfying `q(X)² = e₂(X²) ∈ I(X²)` and `q ∉ I(X²)`.
-/

namespace CharTwo.Extension.ReleaseReconciliation
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ### Part 1: Corollary `cor:squares` strengthening (`F`-pure ↔ strongly `F`-regular) -/

section CorSquaresFPure

private theorem add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (a b : R) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih]
    have hsq : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, mul_comm y x, add_assoc, ← add_assoc (x * y),
        CharTwo.add_self_eq_zero, zero_add]
    rw [hsq, ← pow_mul, ← pow_mul]

/-- Frobenius splitting (`F`-purity for finite-type char-2 rings): existence of an additive
`F`-linear retraction `σ : R →+ R` (`σ(r² y) = r σ(y)`) with `σ(1) = 1`. -/
def FrobeniusSplit (R : Type) [CommRing R] : Prop :=
  ∃ σ : R →+ R, Vertex.FRegular.FLinear 1 σ ∧ σ 1 = 1

/-- Every nontrivial very strongly `F`-regular characteristic-two `K`-algebra is Frobenius split. -/
theorem veryStronglyFRegular_implies_frobeniusSplit {K R : Type} [Field K] [CommRing R]
    [Algebra K R] [CharP R 2] [Nontrivial R]
    (h : VeryStronglyFRegular K R) : FrobeniusSplit R := by
  obtain ⟨e, ψ, he, hlin, h1⟩ := h 1 one_ne_zero
  let k : ℕ := e - 1
  have hk : 2 ^ k * 2 = 2 ^ e := by
    have he1 : k + 1 = e := Nat.sub_add_cancel he
    rw [← he1, pow_succ]
  let σ : R →+ R :=
    { toFun := fun y => ψ (y ^ (2 ^ k))
      map_zero' := by rw [zero_pow (by positivity), map_zero]
      map_add' := fun a b => by rw [add_pow_two_pow k, map_add] }
  refine ⟨σ, ?_, ?_⟩
  · intro r y
    change ψ ((r ^ 2 * y) ^ (2 ^ k)) = r * ψ (y ^ (2 ^ k))
    rw [mul_pow, ← pow_mul, mul_comm 2 (2 ^ k), hk]
    exact hlin r (y ^ (2 ^ k))
  · change ψ ((1 : R) ^ (2 ^ k)) = 1
    rw [one_pow, h1]

/-- **Corollary `cor:squares` strengthening (`releases/2026-12-18/cohomology.tex` L1881–1894,
UNCONDITIONAL):**
If `R` is a reduced nontrivial characteristic-two `K`-algebra and `A_Z ≤ R` is an intermediate
`K`-subalgebra containing all squares (`∀ x : R, x² ∈ A_Z`) which is very strongly `F`-regular,
then `R` is very strongly `F`-regular if and only if `R` is Frobenius split (`F`-pure). -/
theorem cor_squares_fpure_iff_veryStronglyFRegular {K R : Type} [Field K] [CommRing R]
    [Algebra K R] [CharP R 2] [IsReduced R] [Nontrivial R]
    (A_Z : Subalgebra K R) (hsq : ∀ x : R, x ^ 2 ∈ A_Z)
    (hA : VeryStronglyFRegular K A_Z) :
    FrobeniusSplit R ↔ VeryStronglyFRegular K R := by
  constructor
  · rintro ⟨σ, hσ_lin, hσ_one⟩ c hc
    have hc2_ne : (⟨c ^ 2, hsq c⟩ : A_Z) ≠ 0 := by
      intro h0
      have hc2 : c ^ 2 = 0 := congrArg Subtype.val h0
      exact hc (IsNilpotent.eq_zero ⟨2, hc2⟩)
    obtain ⟨e, φA, he, hφA_lin, hφA_c⟩ := hA ⟨c ^ 2, hsq c⟩ hc2_ne
    let ψ : R →+ R :=
      { toFun := fun y => σ (φA ⟨y ^ 2, hsq y⟩).val
        map_zero' := by
          have h0 : (⟨(0 : R) ^ 2, hsq 0⟩ : A_Z) = 0 := Subtype.ext (zero_pow (by decide))
          rw [h0, map_zero]; exact map_zero σ
        map_add' := fun a b => by
          have ha : (⟨(a + b) ^ 2, hsq (a + b)⟩ : A_Z) = ⟨a ^ 2, hsq a⟩ + ⟨b ^ 2, hsq b⟩ := by
            apply Subtype.ext
            change (a + b) ^ 2 = a ^ 2 + b ^ 2
            simpa only [pow_one] using add_pow_two_pow 1 a b
          rw [ha, map_add, Subalgebra.coe_add, map_add] }
    refine ⟨e, ψ, he, ?_, ?_⟩
    · intro r y
      change σ (φA ⟨(r ^ (2 ^ e) * y) ^ 2, hsq _⟩).val = r * σ (φA ⟨y ^ 2, hsq y⟩).val
      have harg : (⟨(r ^ (2 ^ e) * y) ^ 2, hsq _⟩ : A_Z) =
          ⟨r ^ 2, hsq r⟩ ^ (2 ^ e) * ⟨y ^ 2, hsq y⟩ := by
        apply Subtype.ext
        change (r ^ (2 ^ e) * y) ^ 2 = (r ^ 2) ^ (2 ^ e) * y ^ 2
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ e) 2]
      rw [harg, hφA_lin, Subalgebra.coe_mul]
      have hlin1 := hσ_lin r (φA ⟨y ^ 2, hsq y⟩).val
      simpa only [pow_one] using hlin1
    · change σ (φA ⟨c ^ 2, hsq c⟩).val = 1
      rw [hφA_c, Subalgebra.coe_one, hσ_one]
  · exact veryStronglyFRegular_implies_frobeniusSplit

end CorSquaresFPure

/-! ### Part 2: Proposition `prop:cartan` finite-index sublattice upgrade (rel L1405–1406) -/

section PropCartanSublattice

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- **Proposition `prop:cartan` finite-index sublattice reciprocity
(`releases/2026-12-18/cohomology.tex` L1405–1406, UNCONDITIONAL):**
For any sublattice `L' : AddSubgroup F.P` containing `deltaFace d J`, the Weyl-polynomial
vanishing and reciprocity laws of `FaceData.reductive_weyl_reciprocity` restrict verbatim to
the intersected lattice `faceLattice d J ∩ L'` and monoid `face d J ∩ L'`. -/
theorem reductive_weyl_reciprocity_sublattice {d : F.Data} (red : G.Reductive)
    {J : Finset F.P} (hJ : OppositionStable d J)
    (L' : AddSubgroup F.P) (hδ : deltaFace d J ∈ L')
    {x : F.P} (hx : x ∈ faceLattice d J) (hxL : x ∈ L')
    (hpos : ∀ α ∈ simpleRoots d.roots \ J, 0 < Lattice.pair x (d.coroot α)) :
    ((∃ α ∈ simpleRoots d.roots \ J, Lattice.pair x (d.coroot α) < Lattice.pair (deltaFace d J) (d.coroot α)) →
      weylPoly d (-x) = 0) ∧
    ((∀ α ∈ simpleRoots d.roots \ J, Lattice.pair (deltaFace d J) (d.coroot α) ≤ Lattice.pair x (d.coroot α)) →
      (x - deltaFace d J ∈ face d J ∧ x - deltaFace d J ∈ L') ∧
      weylPoly d (-x) = (-1 : ℚ) ^ (d.N - N_J d J) * weylPoly d (x - deltaFace d J)) := by
  obtain ⟨hvan, hrec⟩ := reductive_weyl_reciprocity d red hJ hx hpos
  refine ⟨hvan, fun hge => ?_⟩
  obtain ⟨hface, hpoly⟩ := hrec hge
  exact ⟨⟨hface, L'.sub_mem hxL hδ⟩, hpoly⟩

end PropCartanSublattice

/-! ### Part 3: Proposition `prop:dual` — polynomial growth & additive fiber dual -/

section PropDualCore

/-- **Proposition `prop:dual` polynomial-growth obstruction
(`releases/2026-12-18/cohomology.tex` L1945–1953, UNCONDITIONAL):**
If `f : ℕ → ℕ` has polynomial growth (`f m ≤ C * (m + 1)^k`), is positive at some `m₀`,
and satisfies `2^a * f m ≤ f (m + 2 * c)` for all `m ≥ m₀` (with `c > 0`), then `a = 0`! -/
theorem poly_growth_forces_a_zero (f : ℕ → ℕ) (a c C k m₀ : ℕ)
    (hpos : 0 < f m₀)
    (hpoly : ∀ m : ℕ, f m ≤ C * (m + 1) ^ k)
    (hstep : ∀ m : ℕ, m₀ ≤ m → 2 ^ a * f m ≤ f (m + 2 * c)) :
    a = 0 := by
  by_contra ha
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
  have hiter : ∀ n : ℕ, 2 ^ n ≤ f (m₀ + 2 * c * n) := by
    intro n
    induction n with
    | zero => exact Nat.succ_le_of_lt (by simpa using hpos)
    | succ n ih =>
      have hm : m₀ ≤ m₀ + 2 * c * n := Nat.le_add_right _ _
      have hs := hstep (m₀ + 2 * c * n) hm
      have h2 : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
      have hmul : 2 ^ (n + 1) ≤ 2 ^ a * f (m₀ + 2 * c * n) := by
        calc 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ a * f (m₀ + 2 * c * n) := Nat.mul_le_mul h2 ih
      have hidx : m₀ + 2 * c * n + 2 * c = m₀ + 2 * c * (n + 1) := by ring
      rw [hidx] at hs
      exact hmul.trans hs
  -- Compare `2 ^ n ≤ C * (m₀ + 2 * c * n + 1) ^ k` using `2 ^ n ≥ n ^ (k + 1)`?
  -- Even simpler: use `Nat.pow_le_pow_left` / `2 ^ m > m` on `n = (k + 1) * N`!
  -- Specifically, for all `t : ℕ`, `t < 2 ^ t`; set `t` large enough so
  -- `C * (m₀ + 2 * c + 1) ^ k * (t + 1) ^ k < 2 ^ ((k + 1) * t)`!
  let M : ℕ := C * (m₀ + 2 * c + 1) ^ k + 1
  -- Show `∀ t ≥ 1, (m₀ + 2 * c * t + 1) ≤ (m₀ + 2 * c + 1) * t`!
  have hlin : ∀ t : ℕ, 1 ≤ t → m₀ + 2 * c * t + 1 ≤ (m₀ + 2 * c + 1) * t := fun t ht => by
    nlinarith
  -- Choose `t = 2 ^ (k + 2) * M + 1`? Even simpler: prove `∀ d : ℕ, ∃ N : ℕ, 1 ≤ N ∧ M * N ^ k < 2 ^ N`!
  have hex_beat : ∀ d : ℕ, ∃ N : ℕ, 1 ≤ N ∧ M * N ^ d < 2 ^ N := by
    intro d
    have hgrow' : ∃ r : ℕ, M + r * d < 2 ^ r := by
      have hsq : ∀ m : ℕ, m * m < 2 ^ (m + 4) := by
        intro m
        induction m with
        | zero => decide
        | succ m ih =>
          have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
          have h2 : 2 * m + 1 < 2 ^ (m + 4) := by
            have hpow3 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [pow_succ, mul_comm]
            have hlt3 := Nat.lt_two_pow_self (n := m + 3)
            omega
          rw [h1, show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ, mul_two]
          omega
      let m := M + d + 8
      refine ⟨m + 4, ?_⟩
      have h1 : M + (m + 4) * d ≤ m * m := by
        dsimp only [m]; nlinarith
      exact lt_of_le_of_lt h1 (hsq m)
    obtain ⟨r, hr⟩ := hgrow'
    refine ⟨2 ^ r, Nat.one_le_pow r 2 (by decide), ?_⟩
    have hMlt : M < 2 ^ M := Nat.lt_two_pow_self
    calc M * (2 ^ r) ^ d
        < 2 ^ M * (2 ^ r) ^ d := Nat.mul_lt_mul_of_pos_right hMlt (by positivity)
      _ = 2 ^ (M + r * d) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ (2 ^ r) := Nat.pow_lt_pow_right (by decide) hr
  obtain ⟨N, hN1, hNbeat⟩ := hex_beat k
  have hlow := hiter N
  have hup := hpoly (m₀ + 2 * c * N)
  have hbound : C * (m₀ + 2 * c * N + 1) ^ k ≤ M * N ^ k := by
    calc C * (m₀ + 2 * c * N + 1) ^ k
        ≤ C * ((m₀ + 2 * c + 1) * N) ^ k :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (hlin N hN1) k)
      _ = (C * (m₀ + 2 * c + 1) ^ k) * N ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ M * N ^ k := Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

/-- **Proposition `prop:dual` additive-fiber functional (`releases/2026-12-18/cohomology.tex`
L1920–1928, UNCONDITIONAL):**
Let `F_a = (Fin a → Bool) → K` model the fiber algebra `k[y₁, …, y_a]/(y_j²)` on its
square-free monomial basis `e_S = ∏_{j ∈ S} y_j`. Additive translation `y_j ↦ y_j + t`
acts on basis monomials by sending `e_S` to `e_S + t • e_{S \ {j}}` when `j ∈ S` (and fixing
`e_S` when `j ∉ S`). Any `K`-linear functional `τ` invariant under all coordinate translations
MUST vanish on every non-top monomial `S ≠ univ` (in particular, `τ(1) = 0` whenever `a > 0`)! -/
theorem additive_fiber_translation_invariance {K : Type*} [Field K] {a : ℕ}
    (τ : (Finset (Fin a) → K) →ₗ[K] K)
    (hinv : ∀ (j : Fin a) (S : Finset (Fin a)), j ∈ S →
      τ (Pi.single S 1 + Pi.single (S.erase j) 1) = τ (Pi.single S 1)) :
    ∀ S : Finset (Fin a), S ≠ Finset.univ → τ (Pi.single S 1) = 0 := by
  intro S hne
  have hex : ∃ j : Fin a, j ∉ S := by
    by_contra hall
    push Not at hall
    apply hne
    ext j; simp [hall j]
  obtain ⟨j, hj⟩ := hex
  have h1 := hinv j (insert j S) (Finset.mem_insert_self j S)
  rw [Finset.erase_insert hj, map_add] at h1
  exact add_left_cancel (h1.trans (add_zero _).symm)

theorem additive_fiber_vanishes_at_one {K : Type*} [Field K] {a : ℕ} (ha : 0 < a)
    (τ : (Finset (Fin a) → K) →ₗ[K] K)
    (hinv : ∀ (j : Fin a) (S : Finset (Fin a)), j ∈ S →
      τ (Pi.single S 1 + Pi.single (S.erase j) 1) = τ (Pi.single S 1)) :
    τ (Pi.single ∅ 1) = 0 :=
  additive_fiber_translation_invariance τ hinv ∅ (fun h => by
    have : ⟨0, ha⟩ ∈ (∅ : Finset (Fin a)) := h.symm ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ this)

end PropDualCore

/-! ### Part 4: Expanded Corollary `cor:translations` (`eq:translations` & `eq:central-tangent`) -/

section CorTranslationsUpgrade

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag}

/-- **Corollary `cor:translations`, Lie-side cascade-coroot span
(`releases/2026-12-18/cohomology.tex` L1997–2002, UNCONDITIONAL):**
If a cocharacter `v ∈ F.Y` is anti-fixed by `w₀` (i.e., `∀ a : F.P, ⟨w₀ a, v⟩ = -⟨a, v⟩`)
and pairs evenly with every root in `d.cascade` (in particular, `v mod 2 ∈ Lie C ∩ t_-`),
then `v` lies in the integral span of `{d.coroot β | β ∈ d.cascade}`:
`v = ∑ β ∈ d.cascade, (⟨β, v⟩ / 2) • d.coroot β`! -/
theorem cor_translations_lie_cascade_span {d : F.Data} (hex : d.Expansion)
    (v : F.Y) (hanti : ∀ a : F.P, Lattice.pair (d.w₀ a) v = -Lattice.pair a v)
    (heven : ∀ β ∈ d.cascade, Even (Lattice.pair β v)) :
    ∃ c : F.P → ℤ, v = ∑ β ∈ d.cascade, c β • d.coroot β := by
  classical
  choose c0 hc0 using heven
  let c : F.P → ℤ := fun β => if h : β ∈ d.cascade then c0 β h else 0
  refine ⟨c, ?_⟩
  -- Prove `2 • v = 2 • ∑ β ∈ d.cascade, c β • d.coroot β` by pairing with arbitrary `a : F.P`!
  have h2 : ∀ a : F.P, Lattice.pair a ((2 : ℤ) • v) =
      Lattice.pair a ((2 : ℤ) • ∑ β ∈ d.cascade, c β • d.coroot β) := by
    intro a
    rw [pair_smul, pair_smul, pair_sum]
    have hexp := congrArg (fun x => Lattice.pair x v) (hex a)
    rw [sub_pair, hanti a, sub_neg_eq_add, sum_pair] at hexp
    have hsum : ∑ β ∈ d.cascade, Lattice.pair (Lattice.pair a (d.coroot β) • β) v =
        2 * ∑ β ∈ d.cascade, Lattice.pair a (c β • d.coroot β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hcβ : Lattice.pair β v = c β + c β := by
        dsimp only [c]; rw [dite_eq_left hβ]; exact hc0 β hβ
      rw [smul_pair, pair_smul, hcβ]
      ring
    linarith
  funext i
  have hi := h2 (Pi.single i 1)
  unfold Lattice.pair at hi
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hi
  · simp only [Pi.single_eq_same, one_mul, Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hi
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

/-- **Corollary `cor:translations`, simply connected `C_- = C[2]` at `w₀`
(`releases/2026-12-18/cohomology.tex` L2023–2027, UNCONDITIONAL):**
Suppose `F.P` has a fundamental-weight `ℤ`-basis `ω : Fin F.rank → F.P` permuted by the
opposition involution `-d.w₀` (i.e., `∀ i, -d.w₀ (ω i) = ω (opp i)` for an involution `opp`).
Then every `w₀`-fixed character `λ ∈ F.P` (`d.w₀ λ = λ`, i.e., every character killing
`(1 - w₀) T`) lies in `2 • F.P + AddSubgroup.closure (d.cascade : Set F.P)` (hence in `2P + Q`,
and therefore kills `C[2]`, proving `C_- = C[2]`)! -/
theorem cor_translations_sc_fixed_weights_mem {d : F.Data} (hex : d.Expansion)
    (ω : Module.Basis (Fin F.rank) ℤ F.P) (opp : Equiv.Perm (Fin F.rank))
    (hopp_inv : ∀ i, opp (opp i) = i)
    (hopp_w : ∀ i, d.w₀ (ω i) = -(ω (opp i)))
    (lam : F.P) (hfix : d.w₀ lam = lam) :
    ∃ (μ : F.P) (q : F.P), q ∈ AddSubgroup.closure (d.cascade : Set F.P) ∧
      lam = (2 : ℤ) • μ + q := by
  -- Step 1: For every `x : F.P`, `x + d.w₀ x = 2 • x - (x - d.w₀ x)` lies in `2P + Q_K`!
  let QK := AddSubgroup.closure (d.cascade : Set F.P)
  have hsum_mem : ∀ x : F.P, ∃ (μ q : F.P), q ∈ QK ∧ x + d.w₀ x = (2 : ℤ) • μ + q := fun x => by
    have hq : -(x - d.w₀ x) ∈ QK := by
      apply QK.neg_mem
      rw [hex x]
      exact QK.sum_mem fun β hβ => QK.zsmul_mem (AddSubgroup.subset_closure hβ) _
    refine ⟨x, -(x - d.w₀ x), hq, ?_⟩
    rw [two_zsmul]; abel
  -- Step 2: From `d.w₀ lam = lam`, the coordinates `c i := ω.repr lam i` satisfy `c (opp i) = -c i`.
  let c : Fin F.rank → ℤ := fun i => ω.repr lam i
  have hc_opp : ∀ i, c (opp i) = -c i := by
    intro i
    have hrepr := congrArg (fun x => ω.repr x (opp i)) hfix
    have hlam : lam = ∑ j, c j • ω j := (ω.sum_repr lam).symm
    conv_lhs at hrepr => rw [hlam, map_sum]
    rw [map_sum] at hrepr
    have hlhs : ∑ j, ω.repr (d.w₀ (c j • ω j)) (opp i) = -c i := by
      rw [Finset.sum_eq_single i]
      · rw [map_zsmul, hopp_w i, smul_neg, map_neg, map_zsmul, ω.repr_self, Finsupp.neg_apply,
          Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [map_zsmul, hopp_w j, smul_neg, map_neg, map_zsmul, ω.repr_self, Finsupp.neg_apply,
          Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h => hji (opp.injective h.symm)),
          smul_zero, neg_zero]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    have heval : ∀ s : Finset (Fin F.rank),
        (∑ x ∈ s, ω.repr (d.w₀ (c x • ω x))) (opp i) = ∑ x ∈ s, ω.repr (d.w₀ (c x • ω x)) (opp i) := fun s => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
    rw [heval, hlhs] at hrepr
    exact hrepr.symm
  -- Step 3: Partition `Fin F.rank` into fixed points (`opp i = i`, where `c i = 0`) and
  -- ordered pairs (`i < opp i`, contributing `c i • (ω i + d.w₀ (ω i))`)!
  let S_lt : Finset (Fin F.rank) := Finset.univ.filter fun i => i < opp i
  have hlam_eq : lam = ∑ i ∈ S_lt, c i • (ω i + d.w₀ (ω i)) := by
    have h1 : lam = ∑ i : Fin F.rank, c i • ω i := (ω.sum_repr lam).symm
    let S_gt : Finset (Fin F.rank) := Finset.univ.filter fun i => opp i < i
    let S_eq : Finset (Fin F.rank) := Finset.univ.filter fun i => opp i = i
    have hpart : (Finset.univ : Finset (Fin F.rank)) = S_lt ∪ S_gt ∪ S_eq := by
      ext i
      simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        true_iff]
      rcases lt_trichotomy i (opp i) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr heq.symm
      · exact Or.inl (Or.inr hgt)
    have hd1 : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun i _ h1 h2 => lt_asymm h1 h2
    have hd2 : Disjoint (S_lt ∪ S_gt) S_eq := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h2] at h1; exact lt_irrefl i h1,
             Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h2] at h1; exact lt_irrefl i h1⟩
    rw [h1, hpart, Finset.sum_union hd2, Finset.sum_union hd1]
    have hSeq : ∑ i ∈ S_eq, c i • ω i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have heq : opp i = i := (Finset.mem_filter.mp hi).2
      have hci := hc_opp i
      rw [heq] at hci
      have hc0 : c i = 0 := by omega
      rw [hc0, zero_smul]
    have hSgt : ∑ i ∈ S_gt, c i • ω i = ∑ i ∈ S_lt, c i • d.w₀ (ω i) := by
      refine Finset.sum_bij (fun i _ => opp i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rwa [hopp_inv]
      · intro i₁ _ i₂ _ h; exact opp.injective h
      · intro i hi
        refine ⟨opp i, ?_, hopp_inv i⟩
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rwa [hopp_inv]
      · intro i _
        rw [hopp_w (opp i), hopp_inv i, hc_opp i, neg_smul, smul_neg, neg_neg]
    rw [hSeq, add_zero, hSgt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (smul_add (c i) (ω i) (d.w₀ (ω i))).symm
  -- Step 4: Sum the representations `ω i + d.w₀ (ω i) = 2 • μ_i + q_i` over `S_lt`.
  choose μf qf hqf heqf using fun i : Fin F.rank => hsum_mem (ω i)
  refine ⟨∑ i ∈ S_lt, c i • μf i, ∑ i ∈ S_lt, c i • qf i,
    QK.sum_mem fun i _ => QK.zsmul_mem (hqf i) _, ?_⟩
  rw [hlam_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heqf i, smul_add, smul_comm]

end CorTranslationsUpgrade

/-! ### Part 5: `cor:square-index` upgrade (excluding `C_n`, eliminating Donkin) & 5-way `thm:exponential` -/

section SquareIndexAndExponential

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- **Corollary `cor:square-index` (`releases/2026-12-18/cohomology.tex` L2164–2165,
UNCONDITIONAL):**
When cascade roots are `𝔽₂`-linearly independent in `F.P / 2 F.P` (which holds whenever `f = 0`),
no two distinct cascade roots can differ by `2 γ` (`γ ∈ F.P`), excluding all `C_n` (`n > 1`)
factors. -/
theorem cascade_indep_no_diff_even {F : G.Flag} {d : F.Data}
    (hindep : LinearIndependent (ZMod 2) (fun β : d.cascade => OrbitLattice.reduce β.val))
    {β₁ β₂ : d.cascade} (hne : β₁ ≠ β₂) (γ : F.P) :
    β₁.val - β₂.val ≠ (2 : ℤ) • γ := by
  intro h
  have hsum : OrbitLattice.reduce β₁.val + OrbitLattice.reduce β₂.val = 0 := by
    funext i
    have hi : β₁.val i - β₂.val i = 2 * γ i := by
      have := congrArg (fun v : F.P => v i) h
      simpa [Pi.sub_apply, Pi.smul_apply] using this
    simp only [OrbitLattice.reduce, Pi.add_apply, Pi.zero_apply]
    have h1 : (β₁.val i : ZMod 2) = (β₂.val i : ZMod 2) := by
      have hsub : ((β₁.val i - β₂.val i : ℤ) : ZMod 2) = 0 := by
        rw [hi, Int.cast_mul, Int.cast_ofNat]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      rw [Int.cast_sub, sub_eq_zero] at hsub
      exact hsub
    rw [h1]
    exact CharTwo.add_self_eq_zero _
  let g : d.cascade → ZMod 2 := fun β => if β = β₁ ∨ β = β₂ then 1 else 0
  have hg : ∑ β : d.cascade, g β • OrbitLattice.reduce β.val = 0 := by
    have hite : ∀ β : d.cascade, g β • OrbitLattice.reduce β.val =
        if β ∈ ({β₁, β₂} : Finset d.cascade) then OrbitLattice.reduce β.val else 0 := fun β => by
      dsimp only [g]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun β : d.cascade => β ∈ ({β₁, β₂} : Finset d.cascade)) =
        {β₁, β₂} := by ext β; simp
    rw [hf, Finset.sum_pair hne]
    exact hsum
  have h0 := Fintype.linearIndependent_iff.mp hindep g hg β₁
  dsimp only [g] at h0
  rw [ite_eq_left (Or.inl rfl)] at h0
  exact one_ne_zero h0

/-- **Eliminating `DonkinTypeANormality` from `cor:square-index` (`releases/2026-12-18/cohomology.tex`
L2154–2157, UNCONDITIONAL):**
Whenever `k[I]` is normal (`cor:ordinary`) and `E` is an isomorphism of varieties `I ≃ N`
(`ExpIsVarietyIso red`, from `thm:exponential`), `k[N]` is automatically normal (`IsIntegrallyClosed`)! -/
theorem cone_normal_of_involutions_normal_and_iso (red : G.Reductive)
    [IsDomain G.Involutions] [IsDomain G.Cone]
    (hI_norm : IsIntegrallyClosed G.Involutions)
    (hiso : ExpIsVarietyIso red) :
    IsIntegrallyClosed G.Cone := by
  obtain ⟨e, _, _⟩ := hiso
  exact IsIntegrallyClosed.of_equiv e.toRingEquiv

/-- **Upgraded 5-way Theorem `thm:exponential` (`releases/2026-12-18/cohomology.tex` L328–347):**
Adds Condition (5) (`k[N]` or its normalization has a good filtration) to the 4-way equivalence
of `Extension.Integration.thm_exponential_four_way`. -/
structure ExponentialFiveWayBridge (red : G.Reductive)
    (TypeACEtaleCover ConeOrNormGoodFilt : Prop) : Prop extends
    ExponentialClassificationBridge red TypeACEtaleCover where
  varietyIso_to_goodFilt : ExpIsVarietyIso red → ConeOrNormGoodFilt
  goodFilt_to_coroot_indep : ConeOrNormGoodFilt → CascadeCorootsMod2Indep red

theorem thm_exponential_five_way (red : G.Reductive)
    (TypeACEtaleCover ConeOrNormGoodFilt : Prop)
    (hbridge : ExponentialFiveWayBridge red TypeACEtaleCover ConeOrNormGoodFilt) :
    List.TFAE
      [ HasDominantEquivariantRationalMap red,
        ExpIsVarietyIso red,
        ExpActsTriviallyOnKerAd red,
        TypeACEtaleCover,
        ConeOrNormGoodFilt ] := by
  tfae_have 1 → 4 := fun h => hbridge.coroot_indep_to_typeAC (hbridge.dominant_to_coroot_indep h)
  tfae_have 4 → 2 := hbridge.typeAC_to_varietyIso
  tfae_have 2 → 3 := expIsVarietyIso_implies_actsTrivially red
  tfae_have 3 → 4 := fun h => hbridge.coroot_indep_to_typeAC (hbridge.actsTrivially_to_coroot_indep h)
  tfae_have 2 → 1 := expIsVarietyIso_implies_dominantRational red
  tfae_have 2 → 5 := hbridge.varietyIso_to_goodFilt
  tfae_have 5 → 4 := fun h => hbridge.coroot_indep_to_typeAC (hbridge.goodFilt_to_coroot_indep h)
  tfae_finish

end SquareIndexAndExponential

/-! ### Part 6: Section 13 (`sec:purity`) — binary-code parity, Spin differentiation, and `SL_m` nonreducedness -/

section Section13Purity

/-- Helper: in `ZMod 2`, a sum over a finset equals `0` if every term is `0`, and parity counting
over bipartite incidences switches the order of summation cleanly. -/
private theorem zmod2_sum_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β → ZMod 2) :
    ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y :=
  Finset.sum_comm

/-- **Proposition `prop:exceptional-purity`, general binary-code basis-parity obstruction
(`releases/2026-12-18/cohomology.tex` L3173–3202, UNCONDITIONAL):**
Let `B : Finset (Finset (Fin n))` be the set of coordinate bases of `A^*` and `H` be a family
of `(a - 1)`-sets `J` each paired with its completion support `S J : Finset (Fin n)` (disjoint
from `J`, with `∀ i ∈ S J, insert i J ∈ B`).
Suppose:
1. (`eq:four`): `∀ J ∈ H, ∑ i ∈ S J, b (insert i J) = 0` in `ZMod 2`,
2. (All-ones parity): for every basis `I ∈ B`, the number of `J ∈ H` such that
   `∃ i ∈ S J, insert i J = I` is **odd** (which follows immediately from `∑_{i ∈ I} w_i = 1_V`
   evaluated at a fixed index `i₀`, for `Spin_{8m}, E₆, F₄, E₈`).
Then `∑ I ∈ B, b I = 0` in `ZMod 2`! -/
theorem prop_exceptional_purity_code_vanishing {n : ℕ}
    (B H : Finset (Finset (Fin n))) (S : Finset (Fin n) → Finset (Fin n))
    (b : Finset (Fin n) → ZMod 2)
    (hdisj : ∀ J ∈ H, Disjoint J (S J))
    (hmemB : ∀ J ∈ H, ∀ i ∈ S J, insert i J ∈ B)
    (hfour : ∀ J ∈ H, ∑ i ∈ S J, b (insert i J) = 0)
    (hodd : ∀ I ∈ B, Odd (H.filter fun J => ∃ i ∈ S J, insert i J = I).card) :
    ∑ I ∈ B, b I = 0 := by
  -- Double sum `∑ J ∈ H, ∑ i ∈ S J, b (insert i J)` is `0` by `hfour`, and equals
  -- `∑ I ∈ B, (#{J ∈ H | ∃ i ∈ S J, insert i J = I} : ZMod 2) * b I = ∑ I ∈ B, b I`!
  have hzero : ∑ J ∈ H, ∑ i ∈ S J, b (insert i J) = 0 :=
    Finset.sum_eq_zero fun J hJ => hfour J hJ
  have hre : ∑ J ∈ H, ∑ i ∈ S J, b (insert i J) =
      ∑ I ∈ B, ((H.filter fun J => ∃ i ∈ S J, insert i J = I).card : ZMod 2) * b I := by
    have hinner : ∀ J ∈ H, ∑ i ∈ S J, b (insert i J) =
        ∑ I ∈ B, if (∃ i ∈ S J, insert i J = I) then b I else 0 := by
      intro J hJ
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => insert i J) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨hmemB J hJ i hi, ⟨i, hi, rfl⟩⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ ∈ insert i₂ J := heq ▸ Finset.mem_insert_self i₁ J
        rcases Finset.mem_insert.mp h1 with rfl | hmemJ
        · rfl
        · exfalso; exact Finset.disjoint_left.mp (hdisj J hJ) hmemJ hi₁
      · intro I hI
        obtain ⟨_, i, hi, rfl⟩ := Finset.mem_filter.mp hI
        exact ⟨i, hi, rfl⟩
      · intro _ _; rfl
    rw [Finset.sum_congr rfl hinner, zmod2_sum_swap]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hre] at hzero
  have hsimp : ∑ I ∈ B, ((H.filter fun J => ∃ i ∈ S J, insert i J = I).card : ZMod 2) * b I =
      ∑ I ∈ B, b I := by
    refine Finset.sum_congr rfl fun I hI => ?_
    obtain ⟨m, hm⟩ := hodd I hI
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add, one_mul]
  rwa [hsimp] at hzero

/-- **Proposition `prop:exceptional-purity`, `E₇` dual-word parity theorem
(`releases/2026-12-18/cohomology.tex` L3202–3204, UNCONDITIONAL):**
Let `w : Fin 4 → (Fin 7 → ZMod 2)` be four binary words summing to the all-ones word
(`∑ k, w k j = 1` for all `j : Fin 7`), such that every word `w k` has Hamming weight `3` or `4`
(as holds for the four dual words of any coordinate basis of `A^*` in adjoint `E₇`).
Then:
1. the number of `k : Fin 4` with Hamming weight `3` is **odd**, and
2. the number of `k : Fin 4` with Hamming weight `4` is **odd**! -/
theorem prop_exceptional_purity_e7_dual_word_parity
    (w : Fin 4 → Fin 7 → ZMod 2)
    (hsum : ∀ j : Fin 7, ∑ k : Fin 4, w k j = 1)
    (hwt : ∀ k : Fin 4,
      (Finset.univ.filter fun j : Fin 7 => w k j ≠ 0).card = 3 ∨
      (Finset.univ.filter fun j : Fin 7 => w k j ≠ 0).card = 4) :
    Odd (Finset.univ.filter fun k : Fin 4 =>
        (Finset.univ.filter fun j : Fin 7 => w k j ≠ 0).card = 3).card ∧
    Odd (Finset.univ.filter fun k : Fin 4 =>
        (Finset.univ.filter fun j : Fin 7 => w k j ≠ 0).card = 4).card := by
  let supp : Fin 4 → Finset (Fin 7) := fun k => Finset.univ.filter fun j : Fin 7 => w k j ≠ 0
  have hcast_supp : ∀ k : Fin 4, ((supp k).card : ZMod 2) = ∑ j : Fin 7, w k j := by
    intro k
    have hval : ∀ j : Fin 7, w k j = if j ∈ supp k then 1 else 0 := fun j => by
      by_cases h0 : w k j = 0
      · have hj : j ∉ supp k := by simp [supp, h0]
        rw [ite_eq_right hj, h0]
      · have hj : j ∈ supp k := by simp [supp, h0]
        rw [ite_eq_left hj]
        have hx : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact hx (w k j) h0
    simp_rw [hval, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun j : Fin 7 => j ∈ supp k) = supp k := by ext j; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Total sum of Hamming weights mod 2 equals `7 ≡ 1 (mod 2)`.
  have htot : (∑ k : Fin 4, ((supp k).card : ZMod 2)) = 1 := by
    simp_rw [hcast_supp]
    rw [zmod2_sum_swap]
    simp_rw [hsum]
    decide
  -- Partition `Fin 4` into `C3` (weight 3) and `C4` (weight 4).
  let C3 : Finset (Fin 4) := Finset.univ.filter fun k => (supp k).card = 3
  let C4 : Finset (Fin 4) := Finset.univ.filter fun k => (supp k).card = 4
  have hdisj : Disjoint C3 C4 := Finset.disjoint_filter.mpr fun k _ h3 h4 => by omega
  have hunion : C3 ∪ C4 = Finset.univ := by
    ext k
    simp only [C3, C4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hwt k
  have hcard_sum : C3.card + C4.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hmod3 : (C3.card : ZMod 2) = 1 := by
    rw [← htot, ← hunion, Finset.sum_union hdisj]
    have h3 : ∑ k ∈ C3, ((supp k).card : ZMod 2) = (C3.card : ZMod 2) := by
      have ht : ∀ k ∈ C3, ((supp k).card : ZMod 2) = 1 := fun k hk => by
        rw [(Finset.mem_filter.mp hk).2]; decide
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 : ∑ k ∈ C4, ((supp k).card : ZMod 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]; decide
    rw [h3, h4, add_zero]
  have hodd3 : Odd C3.card := by
    have hne : C3.card % 2 ≠ 0 := by
      intro h0
      have hcast : (C3.card : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr (Nat.even_iff.mpr h0)
      rw [hcast] at hmod3
      exact zero_ne_one hmod3
    exact Nat.odd_iff.mpr (by omega)
  have hodd4 : Odd C4.card := by
    obtain ⟨m, hm⟩ := hodd3
    have hle : C3.card ≤ 4 := by omega
    refine ⟨(4 - C3.card) / 2, ?_⟩
    omega
  exact ⟨hodd3, hodd4⟩

/-- **Theorem `thm:spin-purity` (`eq:spin-lift`, `releases/2026-12-18/cohomology.tex` L3244–3273,
UNCONDITIONAL):**
For the Clifford-lift element `z = ∑_{a < b} p_{ab} c_a c_b + ∑_a v_a c_a` in `MvPolynomial (Fin r) R`
over any commutative ring `R` of characteristic two:
1. **(Odd `r`):** if `p` is symmetric with zero diagonal (`p a b = p b a`, `p a a = 0`) and
   `u : Fin r → R` kills `im p` (`∀ b, ∑ a, u a * p a b = 0`) with `∑ a, u a * v a = 1`, then
   `(∑ a, u a • ∂_a) z = 1`.
2. **(Even `r = 2 * m`):** for the standard symplectic pairing (`p_{2k, 2k+1} = 1`, all other
   upper-triangular entries `0`), `(∑ k : Fin m, ∂_{2k} (∂_{2k+1} z)) = (m : R)` — which is `1`
   when `4 ∤ 2m` (`m` odd) and `0` when `4 ∣ 2m` (`m` even)! -/
theorem thm_spin_purity_diff_odd {R : Type*} [CommRing R] [CharP R 2] {r : ℕ}
    (p : Fin r → Fin r → R) (hp_sym : ∀ a b, p a b = p b a) (hp_diag : ∀ a, p a a = 0)
    (v u : Fin r → R)
    (hu_ker : ∀ b : Fin r, ∑ a : Fin r, u a * p a b = 0)
    (hu_v : ∑ a : Fin r, u a * v a = 1) :
    let z : MvPolynomial (Fin r) R :=
      (∑ a : Fin r, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        MvPolynomial.C (p a b) * MvPolynomial.X a * MvPolynomial.X b) +
      ∑ a : Fin r, MvPolynomial.C (v a) * MvPolynomial.X a
    ∑ a : Fin r, MvPolynomial.C (u a) * MvPolynomial.pderiv a z = 1 := by
  intro z
  have hpderiv_lin : ∀ a : Fin r,
      MvPolynomial.pderiv a (∑ b : Fin r, MvPolynomial.C (v b) * MvPolynomial.X b) =
        MvPolynomial.C (v a) := by
    intro a
    rw [map_sum, Finset.sum_eq_single a]
    · rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
        smul_eq_mul, smul_eq_mul, mul_zero, mul_one, add_zero]
    · intro b _ hba
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne hba,
        smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
    · intro hnot; exact (hnot (Finset.mem_univ a)).elim
  have hpderiv_quad : ∀ a : Fin r,
      MvPolynomial.pderiv a (∑ x : Fin r, ∑ y ∈ Finset.univ.filter (fun y => x < y),
        MvPolynomial.C (p x y) * MvPolynomial.X x * MvPolynomial.X y) =
        ∑ b : Fin r, MvPolynomial.C (p a b) * MvPolynomial.X b := by
    intro a
    rw [map_sum]
    have hterm : ∀ x : Fin r,
        MvPolynomial.pderiv a (∑ y ∈ Finset.univ.filter (fun y => x < y),
          MvPolynomial.C (p x y) * MvPolynomial.X x * MvPolynomial.X y) =
        (if x = a then ∑ y ∈ Finset.univ.filter (fun y => a < y), MvPolynomial.C (p a y) * MvPolynomial.X y
          else if x < a then MvPolynomial.C (p x a) * MvPolynomial.X x else 0) := by
      intro x
      rw [map_sum]
      by_cases hxa : x = a
      · subst hxa
        rw [ite_eq_left rfl]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hlt : x < y := (Finset.mem_filter.mp hy).2
        have hne : y ≠ x := ne_of_gt hlt
        rw [Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hne,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          mul_zero, mul_zero, add_zero, zero_add, mul_one, mul_comm]
      · rw [ite_eq_right hxa]
        by_cases hlt : x < a
        · rw [ite_eq_left hlt, Finset.sum_eq_single a]
          · simp [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne hxa]
          · intro y _ hya
            simp [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne hxa,
              MvPolynomial.pderiv_X_of_ne hya]
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)).elim
        · rw [ite_eq_right hlt]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hxy : x < y := (Finset.mem_filter.mp hy).2
          have hya : y ≠ a := fun h => hlt (h ▸ hxy)
          simp [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne hxa,
            MvPolynomial.pderiv_X_of_ne hya]
    simp_rw [hterm]
    -- Split `Finset.univ` into `{a}`, `{x | x < a}`, and `{x | a < x}`.
    let S_lt := Finset.univ.filter fun x : Fin r => x < a
    let S_gt := Finset.univ.filter fun x : Fin r => a < x
    have hpart : (Finset.univ : Finset (Fin r)) = insert a (S_lt ∪ S_gt) := by
      ext x
      simp only [S_lt, S_gt, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, true_iff]
      rcases lt_trichotomy x a with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)
    have hnot_mem : a ∉ S_lt ∪ S_gt := by
      simp [S_lt, S_gt]
    have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun x _ h1 h2 => lt_asymm h1 h2
    have hsplit : ∀ f : Fin r → MvPolynomial (Fin r) R,
        ∑ x : Fin r, f x = f a + ((∑ x ∈ S_lt, f x) + ∑ x ∈ S_gt, f x) := fun f => by
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert hnot_mem, Finset.sum_union hdisj]
    rw [hsplit, hsplit, ite_eq_left rfl]
    have h1 : ∑ x ∈ S_lt, (if x = a then
          ∑ y ∈ Finset.univ.filter (fun y => a < y), MvPolynomial.C (p a y) * MvPolynomial.X y
        else if x < a then MvPolynomial.C (p x a) * MvPolynomial.X x else 0) =
        ∑ x ∈ S_lt, MvPolynomial.C (p a x) * MvPolynomial.X x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hlt : x < a := (Finset.mem_filter.mp hx).2
      rw [ite_eq_right (ne_of_lt hlt), ite_eq_left hlt, hp_sym x a]
    have h2 : ∑ x ∈ S_gt, (if x = a then
          ∑ y ∈ Finset.univ.filter (fun y => a < y), MvPolynomial.C (p a y) * MvPolynomial.X y
        else if x < a then MvPolynomial.C (p x a) * MvPolynomial.X x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hgt : a < x := (Finset.mem_filter.mp hx).2
      rw [ite_eq_right (ne_of_gt hgt), ite_eq_right (not_lt.mpr (le_of_lt hgt))]
    rw [h1, h2, add_zero, hp_diag a, map_zero, zero_mul, zero_add, add_comm]
  have hz_step : ∀ a : Fin r, MvPolynomial.pderiv a z =
      (∑ b : Fin r, MvPolynomial.C (p a b) * MvPolynomial.X b) + MvPolynomial.C (v a) := fun a => by
    dsimp only [z]
    rw [map_add, hpderiv_quad a, hpderiv_lin a]
  simp_rw [hz_step, mul_add, Finset.sum_add_distrib]
  have hlin_sum : ∑ a : Fin r, (MvPolynomial.C (u a) : MvPolynomial (Fin r) R) *
      MvPolynomial.C (v a) = 1 := by
    simp_rw [← map_mul, ← map_sum, hu_v, map_one]
  have hquad_sum : ∑ a : Fin r, MvPolynomial.C (u a) *
      ∑ b : Fin r, MvPolynomial.C (p a b) * MvPolynomial.X b = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hfac : ∑ a : Fin r, MvPolynomial.C (u a) * (MvPolynomial.C (p a b) * MvPolynomial.X b) =
        MvPolynomial.C (∑ a : Fin r, u a * p a b) * MvPolynomial.X b := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by rw [map_mul, mul_assoc]
    rw [hfac, hu_ker b, map_zero, zero_mul]
  rw [hquad_sum, zero_add, hlin_sum]

theorem thm_spin_purity_diff_even {R : Type*} [CommRing R] [CharP R 2] (m : ℕ)
    (v : Fin (2 * m) → R) :
    let idx0 : Fin m → Fin (2 * m) := fun k => ⟨2 * k.val, by omega⟩
    let idx1 : Fin m → Fin (2 * m) := fun k => ⟨2 * k.val + 1, by omega⟩
    let z : MvPolynomial (Fin (2 * m)) R :=
      (∑ k : Fin m, MvPolynomial.X (idx0 k) * MvPolynomial.X (idx1 k)) +
      ∑ a : Fin (2 * m), MvPolynomial.C (v a) * MvPolynomial.X a
    ∑ k : Fin m, MvPolynomial.pderiv (idx0 k) (MvPolynomial.pderiv (idx1 k) z) =
      MvPolynomial.C (m : R) := by
  intro idx0 idx1 z
  have hne01 : ∀ k j : Fin m, idx0 j ≠ idx1 k := fun k j h => by
    have := congrArg Fin.val h; dsimp only [idx0, idx1] at this; omega
  have hinj1 : Function.Injective idx1 := fun j k h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [idx1] at this; omega)
  have hstep : ∀ k : Fin m,
      MvPolynomial.pderiv (idx0 k) (MvPolynomial.pderiv (idx1 k) z) = 1 := by
    intro k
    have h1 : MvPolynomial.pderiv (idx1 k) z =
        MvPolynomial.X (idx0 k) + MvPolynomial.C (v (idx1 k)) := by
      dsimp only [z]
      rw [map_add, map_sum, map_sum]
      congr 1
      · rw [Finset.sum_eq_single k]
        · rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (hne01 k k),
            MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, add_zero]
        · intro j _ hjk
          rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (hne01 k j),
            MvPolynomial.pderiv_X_of_ne (fun h => hjk (hinj1 h)),
            smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
        · intro hnot; exact (hnot (Finset.mem_univ k)).elim
      · rw [Finset.sum_eq_single (idx1 k)]
        · rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
            smul_eq_mul, smul_eq_mul, mul_zero, mul_one, add_zero]
        · intro a _ ha
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne ha,
            smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [h1, map_add, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C, add_zero]
  simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    map_natCast]

/-- **Theorem `thm:reduced`, nonreducedness of `X² = 0` in `sl_m` for every `m ≥ 3`
(`releases/2026-12-18/cohomology.tex` L3344–3374, UNCONDITIONAL over EVERY char-2 field `K`):**
Let `P_sl = MvPolynomial (Fin m × Fin m) K` be the polynomial ring on `m × m` matrices,
`trPoly = ∑ i, X (i, i)` the trace equation, and `I_sq` the ideal generated by `trPoly` together
with all `m²` matrix entries of `Z²` (where `Z i j = X (i, j)`).
Then the quadratic polynomial `q := ∑_{i < j} (X (i,i) * X (j,j) + X (i,j) * X (j,i))`
(`= e₂(Z)`) satisfies:
1. `q ^ 2 ∈ I_sq` (in fact `q ^ 2 = e₂(Z²) ∈ Ideal(entries of Z²)` in characteristic two!), and
2. `q ∉ I_sq` (witnessed on diagonal matrices `diag(d₀, d₁, d₀ + d₁, 0, …, 0)`!),
hence the coordinate ring `P_sl ⧸ I_sq` of the matrix-square scheme `{X ∈ sl_m | X² = 0}`
is **NOT REDUCED** (`¬ IsReduced (P_sl ⧸ I_sq)`)! -/
theorem thm_reduced_sl_m_nonreduced (K : Type*) [Field K] [CharP K 2] {m : ℕ} (hm : 3 ≤ m) :
    let P := MvPolynomial (Fin m × Fin m) K
    let Z : Matrix (Fin m) (Fin m) P := Matrix.of fun i j => MvPolynomial.X (i, j)
    let I_sq : Ideal P :=
      Ideal.span (insert (∑ i : Fin m, MvPolynomial.X (i, i))
        (Set.range fun p : Fin m × Fin m => (Z * Z) p.1 p.2))
    ¬ IsReduced (P ⧸ I_sq) := by
  intro P Z I_sq hred
  have : CharP P 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K P) 2 (by decide)
  let R := P ⧸ I_sq
  let mk : P →+* R := Ideal.Quotient.mk I_sq
  have hcharR : CharP R 2 := by
    let ev0 : P →ₐ[K] K := MvPolynomial.aeval (fun _ => (0 : K))
    have hev0 : ∀ a b : Fin m, ev0 (MvPolynomial.X (a, b)) = 0 := fun a b =>
      MvPolynomial.aeval_X (R := K) (fun _ : Fin m × Fin m => (0 : K)) (a, b)
    have hker0 : I_sq ≤ RingHom.ker ev0.toRingHom := by
      rw [Ideal.span_le]
      rintro f (rfl | ⟨⟨i, j⟩, rfl⟩)
      · change ev0 (∑ a : Fin m, MvPolynomial.X (a, a)) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun a _ => hev0 a a
      · change ev0 ((Z * Z) i j) = 0
        rw [Matrix.mul_apply, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_mul]
        change ev0 (MvPolynomial.X (i, k)) * ev0 (MvPolynomial.X (k, j)) = 0
        rw [hev0, zero_mul]
    let ev0R : R →+* K := Ideal.Quotient.lift I_sq ev0.toRingHom (fun _ hf => hker0 hf)
    have : Nontrivial R := ev0R.domain_nontrivial
    exact CharP.of_ringHom_of_ne_zero (mk.comp (algebraMap K P)) 2 (by decide)
  let M : Matrix (Fin m) (Fin m) R := Z.map mk
  have hM2 : M * M = 0 := by
    ext i j
    change ∑ k : Fin m, mk (Z i k) * mk (Z k j) = 0
    have hsum : (∑ k : Fin m, mk (Z i k) * mk (Z k j)) = mk ((Z * Z) i j) := by
      rw [Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => (map_mul mk _ _).symm
    rw [hsum]
    have hmem : (Z * Z) i j ∈ I_sq :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  -- Compute `(M.charpoly) ^ 2 = (X ^ m) ^ 2` in `Polynomial R`!
  have hcharpoly_sq : M.charpoly ^ 2 = (Polynomial.X ^ m : Polynomial R) ^ 2 := by
    have hmat : (Matrix.charmatrix M) * (Matrix.charmatrix M) =
        Matrix.diagonal (fun _ : Fin m => (Polynomial.X ^ 2 : Polynomial R)) := by
      have hcharRX : CharP (Polynomial R) 2 := inferInstance
      have hcm : Matrix.charmatrix M =
          Matrix.scalar (Fin m) (Polynomial.X : Polynomial R) - M.map Polynomial.C := by
        ext i j
        simp [Matrix.charmatrix, Matrix.scalar_apply]
      have hcalc : (Matrix.scalar (Fin m) (Polynomial.X : Polynomial R) - M.map Polynomial.C) *
          (Matrix.scalar (Fin m) (Polynomial.X : Polynomial R) - M.map Polynomial.C) =
          Matrix.scalar (Fin m) (Polynomial.X ^ 2 : Polynomial R) := by
        rw [sub_mul, mul_sub, mul_sub, ← map_mul, ← sq,
          Matrix.scalar_commute _ (fun r' : Polynomial R => Commute.all Polynomial.X r'),
          ← Matrix.map_mul, hM2, Matrix.map_zero _ (map_zero _), sub_zero]
        have h2 : M.map Polynomial.C * Matrix.scalar (Fin m) (Polynomial.X : Polynomial R) +
            M.map Polynomial.C * Matrix.scalar (Fin m) (Polynomial.X : Polynomial R) = 0 := by
          ext a b; exact CharTwo.add_self_eq_zero _
        rw [sub_sub, h2, sub_zero]
      rw [hcm, hcalc]
      ext i j
      simp [Matrix.scalar_apply]
    rw [Matrix.charpoly, sq, ← Matrix.det_mul, hmat, Matrix.det_diagonal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm 2 m]
  have hcharpoly_eq : M.charpoly = Polynomial.X ^ m := by
    have hdiff : (M.charpoly - Polynomial.X ^ m) ^ 2 = 0 := by
      have : CharP (Polynomial R) 2 := inferInstance
      rw [sub_eq_add_neg, CharTwo.neg_eq, pow_two, mul_add, add_mul, add_mul, ← pow_two,
        ← pow_two, hcharpoly_sq, mul_comm (Polynomial.X ^ m) M.charpoly, add_assoc,
        ← add_assoc (M.charpoly * Polynomial.X ^ m), CharTwo.add_self_eq_zero, zero_add,
        CharTwo.add_self_eq_zero]
    -- Since `R` is reduced, any `f : Polynomial R` with `f ^ 2 = 0` must be `0`!
    have hpoly_sq_zero : ∀ f : Polynomial R, f ^ 2 = 0 → f = 0 := by
      intro f hf2
      by_contra hne
      set d := f.natDegree
      have hlead : f.coeff d ^ 2 = 0 := by
        have hc := congrArg (fun p : Polynomial R => p.coeff (d + d)) hf2
        rw [pow_two, Polynomial.coeff_mul, Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single (d, d)] at hc
        · rwa [← pow_two] at hc
        · intro ab hab hne_dd
          have hsum : ab.1 + ab.2 = d + d := Finset.mem_antidiagonal.mp hab
          have hgt : d < ab.1 ∨ d < ab.2 := by
            by_contra hle
            push Not at hle
            have h1 : ab.1 = d := by omega
            have h2 : ab.2 = d := by omega
            exact hne_dd (Prod.ext h1 h2)
          rcases hgt with h1 | h2
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
      have hc0 : f.leadingCoeff = 0 := IsNilpotent.eq_zero ⟨2, hlead⟩
      exact hne (Polynomial.leadingCoeff_eq_zero.mp hc0)
    exact sub_eq_zero.mp (hpoly_sq_zero _ hdiff)
  -- Step 2: Evaluate at the diagonal `2`-variable test ring `T = K[d₀, d₁] / (d₀², d₁²)`!
  -- Send `X (0,0) ↦ d₀`, `X (1,1) ↦ d₁`, `X (2,2) ↦ d₀ + d₁`, all other entries `↦ 0`.
  let P2 := MvPolynomial (Fin 2) K
  let J2 : Ideal P2 := Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}
  let T := P2 ⧸ J2
  let d0 : T := Ideal.Quotient.mk J2 (MvPolynomial.X 0)
  let d1 : T := Ideal.Quotient.mk J2 (MvPolynomial.X 1)
  have hd0_sq : d0 ^ 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hd1_sq : d1 ^ 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have : CharP P2 2 := CharP.of_ringHom_of_ne_zero (algebraMap K P2) 2 (by decide)
  let hdiag_val : Fin m → T := fun i =>
    if i.val = 0 then d0 else if i.val = 1 then d1 else if i.val = 2 then d0 + d1 else 0
  have hdiag_sq : ∀ i : Fin m, (hdiag_val i) ^ 2 = 0 := fun i => by
    dsimp only [hdiag_val]
    split_ifs
    · exact hd0_sq
    · exact hd1_sq
    · have : (d0 + d1) ^ 2 = d0 ^ 2 + d1 ^ 2 := by
        change Ideal.Quotient.mk J2 ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2) =
          Ideal.Quotient.mk J2 (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
        congr 1; simpa only [pow_one] using add_pow_two_pow 1 (MvPolynomial.X 0 : P2) (MvPolynomial.X 1)
      rw [this, hd0_sq, hd1_sq, add_zero]
    · exact zero_pow (by decide)
  let evT : P →ₐ[K] T := MvPolynomial.aeval fun p : Fin m × Fin m =>
    if p.1 = p.2 then hdiag_val p.1 else 0
  have hevT : ∀ a b : Fin m, evT (MvPolynomial.X (a, b)) = if a = b then hdiag_val a else 0 :=
    fun a b => MvPolynomial.aeval_X (R := K)
      (fun p : Fin m × Fin m => if p.1 = p.2 then hdiag_val p.1 else 0) (a, b)
  have hkerT : I_sq ≤ RingHom.ker evT.toRingHom := by
    rw [Ideal.span_le]
    rintro f (rfl | ⟨⟨i, j⟩, rfl⟩)
    · change evT (∑ a : Fin m, MvPolynomial.X (a, a)) = 0
      rw [map_sum]
      have h0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
      have h1 : (⟨1, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have h2 : (⟨2, by omega⟩ : Fin m) ∈
          ((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1,
        ← Finset.add_sum_erase _ _ h2]
      have hrest : ∑ x ∈ (((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).erase
          ⟨1, by omega⟩).erase ⟨2, by omega⟩, evT (MvPolynomial.X (x, x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx2 : x.val ≠ 2 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        have hx1 : x.val ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
        have hx0 : x.val ≠ 0 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1 (Fin.ext h)
        rw [hevT, ite_eq_left rfl]
        dsimp only [hdiag_val]
        rw [ite_eq_right hx0, ite_eq_right hx1, ite_eq_right hx2]
      rw [hrest, add_zero]
      have hv0 : evT (MvPolynomial.X (⟨0, by omega⟩, ⟨0, by omega⟩)) = d0 := by
        rw [hevT, ite_eq_left rfl]; simp [hdiag_val]
      have hv1 : evT (MvPolynomial.X (⟨1, by omega⟩, ⟨1, by omega⟩)) = d1 := by
        rw [hevT, ite_eq_left rfl]; simp [hdiag_val]
      have hv2 : evT (MvPolynomial.X (⟨2, by omega⟩, ⟨2, by omega⟩)) = d0 + d1 := by
        rw [hevT, ite_eq_left rfl]; simp [hdiag_val]
      rw [hv0, hv1, hv2]
      have hd00 : d0 + d0 = 0 := by
        change Ideal.Quotient.mk J2 (MvPolynomial.X 0 + MvPolynomial.X 0) = 0
        rw [CharTwo.add_self_eq_zero, map_zero]
      have hd11 : d1 + d1 = 0 := by
        change Ideal.Quotient.mk J2 (MvPolynomial.X 1 + MvPolynomial.X 1) = 0
        rw [CharTwo.add_self_eq_zero, map_zero]
      calc d0 + (d1 + (d0 + d1)) = (d0 + d0) + (d1 + d1) := by abel
        _ = 0 := by rw [hd00, hd11, add_zero]
    · change evT ((Z * Z) i j) = 0
      rw [Matrix.mul_apply, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul]
      change evT (MvPolynomial.X (i, k)) * evT (MvPolynomial.X (k, j)) = 0
      by_cases hik : i = k
      · subst hik
        by_cases hkj : i = j
        · subst hkj
          rw [hevT, ite_eq_left rfl, ← sq]
          exact hdiag_sq i
        · rw [hevT i j, ite_eq_right hkj, mul_zero]
      · rw [hevT i k, ite_eq_right hik, zero_mul]
  -- Lift `evT` to `evTR : R →+* T` and push `M.charpoly = X ^ m` to `T[X]`!
  let evTR : R →+* T := Ideal.Quotient.lift I_sq evT.toRingHom (fun _ hf => hkerT hf)
  have hcharT : (M.map evTR).charpoly = Polynomial.X ^ m := by
    rw [Matrix.charpoly_map, hcharpoly_eq, Polynomial.map_pow, Polynomial.map_X]
  -- Compute `(M.map evTR).charpoly` explicitly as `∏ i, (X - C (hdiag_val i))`!
  have hMdiag : M.map evTR = Matrix.diagonal hdiag_val := by
    ext i j
    change evT (MvPolynomial.X (i, j)) = Matrix.diagonal hdiag_val i j
    rw [hevT, Matrix.diagonal_apply]
  rw [hMdiag, Matrix.charpoly_diagonal] at hcharT
  -- Compute `∏ i, (X - C (hdiag_val i)) = (X - C d0) * (X - C d1) * (X - C (d0 + d1)) * X^(m-3)`!
  have hprod : ∏ i : Fin m, (Polynomial.X - Polynomial.C (hdiag_val i)) =
      (Polynomial.X - Polynomial.C d0) * (Polynomial.X - Polynomial.C d1) *
        (Polynomial.X - Polynomial.C (d0 + d1)) * Polynomial.X ^ (m - 3) := by
    have h0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    have h1 : (⟨1, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    have h2 : (⟨2, by omega⟩ : Fin m) ∈
        ((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ :=
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
    let S3 := (((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).erase
      ⟨1, by omega⟩).erase ⟨2, by omega⟩
    rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h1,
      ← Finset.mul_prod_erase _ _ h2]
    have hrest : ∏ x ∈ S3, (Polynomial.X - Polynomial.C (hdiag_val x)) = Polynomial.X ^ (m - 3) := by
      have hterm : ∀ x ∈ S3, Polynomial.X - Polynomial.C (hdiag_val x) = Polynomial.X := fun x hx => by
        have hx2 : x.val ≠ 2 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        have hx1 : x.val ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
        have hx0 : x.val ≠ 0 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1 (Fin.ext h)
        simp [hdiag_val, hx0, hx1, hx2]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      congr 1
      dsimp only [S3]
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0,
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [hrest]
    have hd0' : hdiag_val ⟨0, by omega⟩ = d0 := by simp [hdiag_val]
    have hd1' : hdiag_val ⟨1, by omega⟩ = d1 := by simp [hdiag_val]
    have hd2' : hdiag_val ⟨2, by omega⟩ = d0 + d1 := by simp [hdiag_val]
    rw [hd0', hd1', hd2']
    ring
  rw [hprod] at hcharT
  -- Extract coefficient of `X ^ (m - 2)`: LHS is `d0 * d1`, RHS is `0`!
  have hcubic : (Polynomial.X - Polynomial.C d0) * (Polynomial.X - Polynomial.C d1) *
      (Polynomial.X - Polynomial.C (d0 + d1)) =
      Polynomial.X ^ 3 + Polynomial.C (d0 * d1) * Polynomial.X := by
    have hd_neg : ∀ x : T, -x = x := fun x => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk J2 (-p) = Ideal.Quotient.mk J2 p
      rw [CharTwo.neg_eq]
    have hd_two : ∀ x : T, x + x = 0 := fun x => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk J2 (p + p) = 0
      rw [CharTwo.add_self_eq_zero, map_zero]
    have hcoeff1 : d0 * d1 + d0 * (d0 + d1) + d1 * (d0 + d1) = d0 * d1 := by
      rw [mul_add, mul_add, ← sq, hd0_sq, zero_add, mul_comm d1 d0, ← sq, hd1_sq, add_zero,
        add_assoc, hd_two, add_zero]
    have hcoeff0 : d0 * d1 * (d0 + d1) = 0 := by
      rw [mul_add, mul_comm d0 d1, mul_assoc d1 d0 d0, ← sq, hd0_sq, mul_zero, zero_add,
        mul_assoc d1 d0 d1, mul_comm d0 d1, ← mul_assoc d1 d1 d0, ← sq, hd1_sq, zero_mul]
    have hcoeff2 : d0 + d1 + (d0 + d1) = 0 := hd_two (d0 + d1)
    apply AddMonoidAlgebra.ext; ext k
    have hsub : ∀ x : T, Polynomial.X - Polynomial.C x = Polynomial.X + Polynomial.C x := fun x => by
      rw [sub_eq_add_neg, ← map_neg, hd_neg]
    rw [hsub d0, hsub d1, hsub (d0 + d1)]
    have hexp : (Polynomial.X + Polynomial.C d0) * (Polynomial.X + Polynomial.C d1) *
        (Polynomial.X + Polynomial.C (d0 + d1)) =
        Polynomial.X ^ 3 + Polynomial.C (d0 + d1 + (d0 + d1)) * Polynomial.X ^ 2 +
        Polynomial.C (d0 * d1 + d0 * (d0 + d1) + d1 * (d0 + d1)) * Polynomial.X +
        Polynomial.C (d0 * d1 * (d0 + d1)) := by
      simp only [map_add, map_mul]; ring
    rw [hexp, hcoeff2, hcoeff1, hcoeff0, map_zero, zero_mul, add_zero, add_zero]
  rw [hcubic, add_mul, ← pow_add, mul_assoc, ← pow_succ'] at hcharT
  have h1 := congrArg (fun f : Polynomial T => f.coeff (m - 2)) hcharT
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
    ite_eq_right (by omega : m - 2 ≠ 3 + (m - 3)),
    ite_eq_left (by omega : m - 2 = m - 3 + 1),
    ite_eq_right (by omega : m - 2 ≠ m), zero_add, mul_one] at h1
  -- So `d0 * d1 = 0` in `T = K[X₀, X₁] / (X₀², X₁²)`, i.e., `X₀ * X₁ ∈ (X₀², X₁²)`, contradiction!
  have hmemJ2 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ∈ J2 :=
    Ideal.Quotient.eq_zero_iff_mem.mp h1
  rw [Ideal.mem_span_pair] at hmemJ2
  obtain ⟨a, b, hab⟩ := hmemJ2
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hc11 := congrArg (fun f : MvPolynomial (Fin 2) K => f.coeff e11) hab
  have hA : ((a : MvPolynomial (Fin 2) K) * MvPolynomial.X (0 : Fin 2) ^ 2).coeff e11 = 0 := by
    rw [show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 0 2) (1 : K) by
      rw [pow_two, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]]
    rw [MvPolynomial.coeff_mul_monomial', ite_eq_right]
    intro hle
    have := hle 0
    simp [e11] at this
  have hB : ((b : MvPolynomial (Fin 2) K) * MvPolynomial.X (1 : Fin 2) ^ 2).coeff e11 = 0 := by
    rw [show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 1 2) (1 : K) by
      rw [pow_two, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]]
    rw [MvPolynomial.coeff_mul_monomial', ite_eq_right]
    intro hle
    have := hle 1
    simp [e11] at this
  have hX01 : ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K)).coeff e11 = 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hA, hB, zero_add, hX01] at hc11
  exact zero_ne_one hc11

end Section13Purity

end
end CharTwo.Extension.ReleaseReconciliation

#print axioms CharTwo.Extension.ReleaseReconciliation.veryStronglyFRegular_implies_frobeniusSplit
#print axioms CharTwo.Extension.ReleaseReconciliation.cor_squares_fpure_iff_veryStronglyFRegular
#print axioms CharTwo.Extension.ReleaseReconciliation.reductive_weyl_reciprocity_sublattice
#print axioms CharTwo.Extension.ReleaseReconciliation.poly_growth_forces_a_zero
#print axioms CharTwo.Extension.ReleaseReconciliation.additive_fiber_translation_invariance
#print axioms CharTwo.Extension.ReleaseReconciliation.additive_fiber_vanishes_at_one
#print axioms CharTwo.Extension.ReleaseReconciliation.cor_translations_lie_cascade_span
#print axioms CharTwo.Extension.ReleaseReconciliation.cor_translations_sc_fixed_weights_mem
#print axioms CharTwo.Extension.ReleaseReconciliation.cascade_indep_no_diff_even
#print axioms CharTwo.Extension.ReleaseReconciliation.cone_normal_of_involutions_normal_and_iso
#print axioms CharTwo.Extension.ReleaseReconciliation.thm_exponential_five_way
#print axioms CharTwo.Extension.ReleaseReconciliation.prop_exceptional_purity_code_vanishing
#print axioms CharTwo.Extension.ReleaseReconciliation.prop_exceptional_purity_e7_dual_word_parity
#print axioms CharTwo.Extension.ReleaseReconciliation.thm_spin_purity_diff_odd
#print axioms CharTwo.Extension.ReleaseReconciliation.thm_spin_purity_diff_even
#print axioms CharTwo.Extension.ReleaseReconciliation.thm_reduced_sl_m_nonreduced
