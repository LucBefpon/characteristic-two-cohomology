import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Finset.Powerset

/-!
# Concrete Examples and Unconditional Identities in Characteristic 2

This file formalizes three unconditional theorem groups from `cohomology.tex` (verbatim math):

1. `ex:nonsplit` (L2902–2915): Nonsplit good filtration for `SL_m` (`m ≥ 4`) in characteristic 2,
   proved both via the full `SL_m(K)` group action (including torus-weight obstruction) and via
   the characteristic-2 Lie/derivation action `ad(E_{1,0})` valid over every field of char 2
   (including `𝔽₂`).
2. `cor:minimal` (L3170–3213): Minimal scalar relations and power-of-two cutoff via Lucas binary
   reduction, characteristic-2 inclusion-exclusion, and the truncated polynomial obstruction
   `k[x_1, …, x_{2s-1}]/(x_i^2)`, together with explicit matrix-equation independence corollaries
   for both `GL_n` and `Sp_{2n}`.
3. `eq:middle` (L2880–2890): The middle-minor product identity `b_I b_J = (det Z_{I, Jᶜ})^2`
   for square-zero `2s × 2s` matrices in characteristic 2, proved via rank factorization and
   characteristic-2 Grassmannian duality.
-/

namespace CharTwo.ExtensionA204.ConcreteExamples

open Matrix

/-! ### Common characteristic-2 helper lemmas -/

section CharTwoHelpers

private lemma two_eq_zero_of_char2_alg {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R] : (2 : R) = 0 := by
  rw [← map_ofNat (algebraMap K R) 2, CharTwo.two_eq_zero, map_zero]

private lemma add_self_eq_zero_of_char2_alg {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R] (x : R) : x + x = 0 := by
  have h2 : (2 : R) = 0 := two_eq_zero_of_char2_alg (K := K) (R := R)
  calc
    x + x = (2 : R) * x := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma neg_eq_self_of_char2_alg {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R] (x : R) : -x = x := by
  have h := add_self_eq_zero_of_char2_alg (K := K) x
  exact neg_eq_of_add_eq_zero_right h

private lemma natCast_eq_mod_two_of_char2_alg {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R] (n : ℕ) : (n : R) = ((n % 2 : ℕ) : R) := by
  have h2 : (2 : R) = 0 := two_eq_zero_of_char2_alg (K := K) (R := R)
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [hdiv]
  push_cast
  rw [h2, zero_mul, zero_add]

private lemma natCast_eq_one_of_mod_two_eq_one {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R] {n : ℕ} (hn : n % 2 = 1) : (n : R) = 1 := by
  rw [natCast_eq_mod_two_of_char2_alg (K := K) n, hn, Nat.cast_one]

private lemma natCast_eq_zero_of_mod_two_eq_zero {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R] {n : ℕ} (hn : n % 2 = 0) : (n : R) = 0 := by
  rw [natCast_eq_mod_two_of_char2_alg (K := K) n, hn, Nat.cast_zero]

end CharTwoHelpers

/-!
## Section 1: `ex:nonsplit` — Nonsplit Good Filtration for `SL_m` (`m ≥ 4`)
-/

section ExNonsplit

/-- The nilpotent cone `𝒩_{SL_m}` of trace-zero square-zero `m × m` matrices over `K`. -/
def N_sl (K : Type*) [Field K] (m : ℕ) : Type _ :=
  {Z : Matrix (Fin m) (Fin m) K // Z ^ 2 = 0 ∧ Matrix.trace Z = 0}

private lemma sl_coe_mul_inv {K : Type*} [Field K] {m : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin m) K) :
    (g : Matrix (Fin m) (Fin m) K) * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
  rfl

private lemma sl_coe_inv_mul {K : Type*} [Field K] {m : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin m) K) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      (g : Matrix (Fin m) (Fin m) K) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
  rfl

/-- Conjugation action `Z ↦ g⁻¹ Z g` of `SL_m(K)` on `N_sl K m`. -/
def conjN_sl {K : Type*} [Field K] {m : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin m) K) (Z : N_sl K m) : N_sl K m :=
  ⟨((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) * Z.1 *
      (g : Matrix (Fin m) (Fin m) K), by
    constructor
    · rw [sq]
      calc
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) * Z.1 * g *
            (((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) * Z.1 * g)
          = ((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) * Z.1 *
              ((g : Matrix (Fin m) (Fin m) K) *
                ((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K)) *
              Z.1 * g := by simp only [Matrix.mul_assoc]
        _ = ((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
              (Z.1 * Z.1) * g := by
            rw [sl_coe_mul_inv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [← sq, Z.2.1, Matrix.mul_zero, Matrix.zero_mul]
    · rw [Matrix.trace_mul_cycle, sl_coe_mul_inv, Matrix.one_mul, Z.2.2]⟩

private lemma conjN_sl_one {K : Type*} [Field K] {m : ℕ} (Z : N_sl K m) :
    conjN_sl (1 : Matrix.SpecialLinearGroup (Fin m) K) Z = Z := by
  apply Subtype.ext
  ext i j
  change ((((1 : Matrix.SpecialLinearGroup (Fin m) K)⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) :
    Matrix (Fin m) (Fin m) K) * Z.1 * (1 : Matrix (Fin m) (Fin m) K)) i j = Z.1 i j
  simp

private lemma conjN_sl_mul {K : Type*} [Field K] {m : ℕ}
    (g h : Matrix.SpecialLinearGroup (Fin m) K) (Z : N_sl K m) :
    conjN_sl (g * h) Z = conjN_sl h (conjN_sl g Z) := by
  apply Subtype.ext
  ext i j
  change ((((g * h)⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
    Z.1 * ((g * h : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K)) i j =
    (((h⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      (((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
        Z.1 * (g : Matrix (Fin m) (Fin m) K)) *
      (h : Matrix (Fin m) (Fin m) K)) i j
  rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_assoc]

/-- Left action of `SL_m(K)` on functions `N_sl K m → K` by `(slAct g f) Z = f (g⁻¹ Z g)`. -/
def slAct {K : Type*} [Field K] {m : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin m) K) (f : N_sl K m → K) : N_sl K m → K :=
  fun Z => f (conjN_sl g Z)

/-- Degree-2 coordinate monomial `Z ↦ Z_{a,b} Z_{c,d}` on `N_sl K m`. -/
def quadMonomial (K : Type*) [Field K] (m : ℕ) (a b c d : Fin m) : N_sl K m → K :=
  fun Z => Z.1 a b * Z.1 c d

/-- The subspace `QuadCone K m` of `N_sl K m → K` spanned by degree-2 monomials `z_{a,b} z_{c,d}`. -/
def QuadCone (K : Type*) [Field K] (m : ℕ) : Submodule K (N_sl K m → K) :=
  Submodule.span K {f : N_sl K m → K | ∃ a b c d : Fin m, f = quadMonomial K m a b c d}

private lemma quadMonomial_mem_QuadCone {K : Type*} [Field K] {m : ℕ} (a b c d : Fin m) :
    quadMonomial K m a b c d ∈ QuadCone K m :=
  Submodule.subset_span ⟨a, b, c, d, rfl⟩

private lemma slAct_mem_QuadCone {K : Type*} [Field K] {m : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin m) K) {f : N_sl K m → K} (hf : f ∈ QuadCone K m) :
    slAct g f ∈ QuadCone K m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, b, c, d, rfl⟩
    set G : Matrix (Fin m) (Fin m) K := g.1
    set Gi : Matrix (Fin m) (Fin m) K := g⁻¹.1
    have hEq : slAct g (quadMonomial K m a b c d) =
        ∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m, ∑ s : Fin m,
          ((Gi a p * G q b) * (Gi c r * G s d)) • quadMonomial K m p q r s := by
      funext Z
      have h1 : ∀ x y : Fin m,
          (Gi * Z.1 * G) x y = ∑ p : Fin m, ∑ q : Fin m, (Gi x p * G q y) * Z.1 p q := by
        intro x y
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        ring
      change (Gi * Z.1 * G) a b * (Gi * Z.1 * G) c d =
        (∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m, ∑ s : Fin m,
          ((Gi a p * G q b) * (Gi c r * G s d)) • quadMonomial K m p q r s) Z
      rw [h1 a b, h1 c d]
      simp only [quadMonomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hEq]
    refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
      Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
    exact Submodule.smul_mem _ _ (quadMonomial_mem_QuadCone p q r s)
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    exact Submodule.add_mem _ hx hy
  · intro k x _ hx
    exact Submodule.smul_mem _ k hx

/-- The honest `SL_m(K)` representation on `QuadCone K m` induced by conjugation on `N_sl K m`. -/
def slRepQuad (K : Type*) [Field K] (m : ℕ) :
    Matrix.SpecialLinearGroup (Fin m) K →* (QuadCone K m →ₗ[K] QuadCone K m) where
  toFun g :=
    { toFun := fun f => ⟨slAct g f.1, slAct_mem_QuadCone g f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f Z
    exact congrArg f.1 (conjN_sl_one Z)
  map_mul' g h := by
    ext f Z
    exact congrArg f.1 (conjN_sl_mul g h Z)

/-- Explicit function `f₀(Z) = Z_{m-2, 0} * Z_{m-1, 0}` on `N_sl K m`. -/
def f0Fun (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) : N_sl K m → K :=
  quadMonomial K m ⟨m - 2, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨0, by omega⟩

/-- Explicit function `minor2(Z) = Z_{m-2, 0} Z_{m-1, 1} + Z_{m-2, 1} Z_{m-1, 0}` on `N_sl K m`. -/
def minor2Fun (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) : N_sl K m → K :=
  quadMonomial K m ⟨m - 2, by omega⟩ ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨1, by omega⟩ +
    quadMonomial K m ⟨m - 2, by omega⟩ ⟨1, by omega⟩ ⟨m - 1, by omega⟩ ⟨0, by omega⟩

/-- Explicit function `f₂(Z) = Z_{m-2, 1} * Z_{m-1, 1}` on `N_sl K m`. -/
def f2Fun (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) : N_sl K m → K :=
  quadMonomial K m ⟨m - 2, by omega⟩ ⟨1, by omega⟩ ⟨m - 1, by omega⟩ ⟨1, by omega⟩

/-- `f₀` as an element of `QuadCone K m`. -/
def f0Quad (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) : QuadCone K m :=
  ⟨f0Fun K m hm, quadMonomial_mem_QuadCone _ _ _ _⟩

/-- `minor2` as an element of `QuadCone K m`. -/
def minor2Quad (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) : QuadCone K m :=
  ⟨minor2Fun K m hm,
    Submodule.add_mem _ (quadMonomial_mem_QuadCone _ _ _ _) (quadMonomial_mem_QuadCone _ _ _ _)⟩

/-- `f₂` as an element of `QuadCone K m`. -/
def f2Quad (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) : QuadCone K m :=
  ⟨f2Fun K m hm, quadMonomial_mem_QuadCone _ _ _ _⟩

/-- The explicit nilpotent witness `Z = E_{m-2, 0} + E_{m-1, 1} ∈ N_sl K m`. -/
def witnessN_sl (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) : N_sl K m :=
  ⟨Matrix.of fun a b =>
      (if a = ⟨m - 2, by omega⟩ ∧ b = ⟨0, by omega⟩ then (1 : K) else 0) +
      (if a = ⟨m - 1, by omega⟩ ∧ b = ⟨1, by omega⟩ then (1 : K) else 0), by
    constructor
    · ext a b
      rw [sq, Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      change ((if a = ⟨m - 2, by omega⟩ ∧ k = ⟨0, by omega⟩ then (1 : K) else 0) +
          (if a = ⟨m - 1, by omega⟩ ∧ k = ⟨1, by omega⟩ then (1 : K) else 0)) *
        ((if k = ⟨m - 2, by omega⟩ ∧ b = ⟨0, by omega⟩ then (1 : K) else 0) +
          (if k = ⟨m - 1, by omega⟩ ∧ b = ⟨1, by omega⟩ then (1 : K) else 0)) = 0
      by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0
        have h1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 2, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h; omega
        have h2 : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h; omega
        simp [h1, h2]
      · by_cases hk1 : k = ⟨1, by omega⟩
        · subst hk1
          have h1 : (⟨1, by omega⟩ : Fin m) ≠ ⟨m - 2, by omega⟩ := by
            intro h; simp [Fin.ext_iff] at h; omega
          have h2 : (⟨1, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
            intro h; simp [Fin.ext_iff] at h; omega
          simp [h1, h2]
        · simp [hk0, hk1]
    · simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_eq_zero fun k _ => ?_
      change (if k = ⟨m - 2, by omega⟩ ∧ k = ⟨0, by omega⟩ then (1 : K) else 0) +
        (if k = ⟨m - 1, by omega⟩ ∧ k = ⟨1, by omega⟩ then (1 : K) else 0) = 0
      have h1 : ¬(k = ⟨m - 2, by omega⟩ ∧ k = ⟨0, by omega⟩) := by
        rintro ⟨ha, hb⟩
        have := congrArg Fin.val (ha.symm.trans hb)
        dsimp at this; omega
      have h2 : ¬(k = ⟨m - 1, by omega⟩ ∧ k = ⟨1, by omega⟩) := by
        rintro ⟨ha, hb⟩
        have := congrArg Fin.val (ha.symm.trans hb)
        dsimp at this; omega
      simp [h1, h2]⟩

private lemma minor2Fun_witness {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m) :
    minor2Fun K m hm (witnessN_sl K m hm) = 1 := by
  have h1 : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; simp [Fin.ext_iff] at h; omega
  have h2 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
    intro h; simp [Fin.ext_iff] at h
  change (witnessN_sl K m hm).1 ⟨m - 2, by omega⟩ ⟨0, by omega⟩ *
      (witnessN_sl K m hm).1 ⟨m - 1, by omega⟩ ⟨1, by omega⟩ +
    (witnessN_sl K m hm).1 ⟨m - 2, by omega⟩ ⟨1, by omega⟩ *
      (witnessN_sl K m hm).1 ⟨m - 1, by omega⟩ ⟨0, by omega⟩ = 1
  simp [witnessN_sl, h1, h1.symm, h2, h2.symm]

/-- `minor2` is nonzero on `N_sl K m` (`m ≥ 4`). -/
theorem minor2_ne_zero (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) :
    minor2Quad K m hm ≠ 0 := by
  intro h
  have hv : minor2Fun K m hm (witnessN_sl K m hm) = 0 :=
    congrArg (fun x : QuadCone K m => x.1 (witnessN_sl K m hm)) h
  rw [minor2Fun_witness hm] at hv
  exact one_ne_zero hv

/-- Predicate for upper-triangular unipotent matrices in `SL_m(K)`. -/
def IsUpperUnipotent {K : Type*} [Field K] {m : ℕ}
    (u : Matrix.SpecialLinearGroup (Fin m) K) : Prop :=
  (∀ i : Fin m, (u : Matrix (Fin m) (Fin m) K) i i = 1) ∧
    (∀ i j : Fin m, j < i → (u : Matrix (Fin m) (Fin m) K) i j = 0)

private lemma inv_isUpperUnipotent {K : Type*} [Field K] {m : ℕ}
    {u : Matrix.SpecialLinearGroup (Fin m) K} (hu : IsUpperUnipotent u) :
    IsUpperUnipotent u⁻¹ := by
  set U : Matrix (Fin m) (Fin m) K := u.1
  set V : Matrix (Fin m) (Fin m) K := u⁻¹.1
  have hu1 : ∀ i : Fin m, U i i = 1 := hu.1
  have hu2 : ∀ i j : Fin m, j < i → U i j = 0 := hu.2
  have hVU : V * U = 1 := sl_coe_inv_mul u
  have hbelow : ∀ (n : ℕ) (i j : Fin m), j.val = n → j < i → V i j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j hj hji
      have hmul : (V * U) i j = 0 := by
        rw [hVU, Matrix.one_apply, ite_eq_right (ne_of_gt hji)]
      rw [Matrix.mul_apply] at hmul
      have hsplit : ∑ k : Fin m, V i k * U k j = V i j * U j j := by
        refine Finset.sum_eq_single j ?_ ?_
        · intro k _ hkj
          by_cases hlt : k < j
          · have hki : k < i := lt_trans hlt hji
            have hVk : V i k = 0 := ih k.val (hj ▸ hlt) i k rfl hki
            rw [hVk, zero_mul]
          · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkj)
            rw [hu2 k j hgt, mul_zero]
        · intro hjmem
          exact absurd (Finset.mem_univ j) hjmem
      rw [hsplit, hu1 j, mul_one] at hmul
      exact hmul
  constructor
  · intro i
    have hmul : (V * U) i i = 1 := by
      rw [hVU, Matrix.one_apply, ite_eq_left rfl]
    rw [Matrix.mul_apply] at hmul
    have hsplit : ∑ k : Fin m, V i k * U k i = V i i * U i i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro k _ hki
        by_cases hlt : k < i
        · rw [hbelow k.val i k rfl hlt, zero_mul]
        · have hgt : i < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hki)
          rw [hu2 k i hgt, mul_zero]
      · intro himem
        exact absurd (Finset.mem_univ i) himem
    rw [hsplit, hu1 i, mul_one] at hmul
    exact hmul
  · intro i j hji
    exact hbelow j.val i j rfl hji

/-- `minor2` is fixed by every upper-triangular unipotent matrix in `SL_m(K)` (highest vector). -/
theorem minor2_upper_fixed {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : 4 ≤ m)
    (u : Matrix.SpecialLinearGroup (Fin m) K) (hu : IsUpperUnipotent u) :
    slRepQuad K m u (minor2Quad K m hm) = minor2Quad K m hm := by
  have hV : IsUpperUnipotent u⁻¹ := inv_isUpperUnipotent hu
  set U : Matrix (Fin m) (Fin m) K := u.1
  set V : Matrix (Fin m) (Fin m) K := u⁻¹.1
  have hu1 : ∀ a : Fin m, U a a = 1 := hu.1
  have hu2 : ∀ a b : Fin m, b < a → U a b = 0 := hu.2
  have hV1 : ∀ a : Fin m, V a a = 1 := hV.1
  have hV2 : ∀ a b : Fin m, b < a → V a b = 0 := hV.2
  set i : Fin m := ⟨m - 2, by omega⟩
  set j : Fin m := ⟨m - 1, by omega⟩
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  set c : K := V i j
  set d : K := U i0 i1
  ext Z
  change (V * Z.1 * U) i i0 * (V * Z.1 * U) j i1 +
      (V * Z.1 * U) i i1 * (V * Z.1 * U) j i0 =
    Z.1 i i0 * Z.1 j i1 + Z.1 i i1 * Z.1 j i0
  have hVZ_j : ∀ q : Fin m, (V * Z.1) j q = Z.1 j q := by
    intro q
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · rw [hV1 j, one_mul]
    · intro k _ hkj
      have hlt : k < j := lt_of_le_of_ne (by show k.val ≤ m - 1; omega) hkj
      rw [hV2 j k hlt, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hVZ_i : ∀ q : Fin m, (V * Z.1) i q = Z.1 i q + c * Z.1 j q := by
    intro q
    rw [Matrix.mul_apply]
    have hij : i ≠ j := by intro h; simp [i, j, Fin.ext_iff] at h; omega
    have hsum : ∑ k : Fin m, V i k * Z.1 k q =
        ∑ k ∈ ({i, j} : Finset (Fin m)), V i k * Z.1 k q := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hlt : k < i := by
        show k.val < m - 2
        have h1 : k.val ≠ m - 2 := fun h => hk.1 (Fin.ext h)
        have h2 : k.val ≠ m - 1 := fun h => hk.2 (Fin.ext h)
        omega
      rw [hV2 i k hlt, zero_mul]
    rw [hsum, Finset.sum_pair hij, hV1 i, one_mul]
  have hR0 : ∀ (M : Matrix (Fin m) (Fin m) K) (a : Fin m), (M * U) a i0 = M a i0 := by
    intro M a
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i0]
    · rw [hu1 i0, mul_one]
    · intro k _ hki0
      have hgt : i0 < k := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hki0)
      rw [hu2 k i0 hgt, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  have hR1 : ∀ (M : Matrix (Fin m) (Fin m) K) (a : Fin m),
      (M * U) a i1 = d * M a i0 + M a i1 := by
    intro M a
    rw [Matrix.mul_apply]
    have h01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
    have hsum : ∑ k : Fin m, M a k * U k i1 =
        ∑ k ∈ ({i0, i1} : Finset (Fin m)), M a k * U k i1 := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hgt : i1 < k := by
        show 1 < k.val
        have h1 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
        have h2 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
        omega
      rw [hu2 k i1 hgt, mul_zero]
    rw [hsum, Finset.sum_pair h01, hu1 i1, mul_one, mul_comm (M a i0) d]
  rw [hR0, hR1, hR0, hR1, hVZ_i, hVZ_i, hVZ_j, hVZ_j]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  calc
    (Z.1 i i0 + c * Z.1 j i0) * (d * Z.1 j i0 + Z.1 j i1) +
        (d * (Z.1 i i0 + c * Z.1 j i0) + (Z.1 i i1 + c * Z.1 j i1)) * Z.1 j i0
      = Z.1 i i0 * Z.1 j i1 + Z.1 i i1 * Z.1 j i0 +
          (2 : K) * (d * Z.1 i i0 * Z.1 j i0 + c * d * Z.1 j i0 * Z.1 j i0 +
            c * Z.1 j i0 * Z.1 j i1) := by ring
    _ = Z.1 i i0 * Z.1 j i1 + Z.1 i i1 * Z.1 j i0 := by rw [h2, zero_mul, add_zero]

/-- Elementary transvection matrix `1 + t • E_{1, 0}` in `SL_m(K)` (`m ≥ 4`). -/
def rootSubgroupE21 {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m) (t : K) :
    Matrix.SpecialLinearGroup (Fin m) K :=
  ⟨(1 : Matrix (Fin m) (Fin m) K) +
      Matrix.of (fun (a b : Fin m) => if a = ⟨1, by omega⟩ ∧ b = ⟨0, by omega⟩ then t else 0), by
    have hlow : ∀ a b : Fin m, a < b →
        ((1 : Matrix (Fin m) (Fin m) K) +
          Matrix.of (fun (a b : Fin m) =>
            if a = ⟨1, by omega⟩ ∧ b = ⟨0, by omega⟩ then t else 0)) a b = 0 := by
      intro a b hab
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, ite_eq_right (ne_of_lt hab),
        zero_add]
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩
      simp [Fin.lt_def] at hab
    have hdet := Matrix.det_of_isLowerTriangular _ (fun a b hab => hlow a b hab)
    rw [hdet]
    refine Finset.prod_eq_one fun a _ => ?_
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
    rw [ite_eq_right, add_zero]
    rintro ⟨h1, h0⟩
    have := congrArg Fin.val (h1.symm.trans h0)
    dsimp at this; omega⟩

private lemma rootSubgroupE21_coe {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m) (t : K) :
    ((rootSubgroupE21 hm t : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      1 + Matrix.of (fun (x y : Fin m) => if x = ⟨1, by omega⟩ ∧ y = ⟨0, by omega⟩ then t else 0) :=
  rfl

private lemma rootSubgroupE21_inv_char2 {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : 4 ≤ m)
    (t : K) : (rootSubgroupE21 hm t)⁻¹ = rootSubgroupE21 hm t := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext a b
  rw [Matrix.SpecialLinearGroup.coe_mul, rootSubgroupE21_coe]
  set E : Matrix (Fin m) (Fin m) K :=
    Matrix.of (fun (x y : Fin m) => if x = ⟨1, by omega⟩ ∧ y = ⟨0, by omega⟩ then t else 0)
  have hE2 : E * E = 0 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    change (if x = ⟨1, by omega⟩ ∧ k = ⟨0, by omega⟩ then t else 0) *
      (if k = ⟨1, by omega⟩ ∧ y = ⟨0, by omega⟩ then t else 0) = 0
    by_cases hk : k = ⟨0, by omega⟩
    · subst hk
      have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
      simp [h01]
    · simp [hk]
  have hmul : (1 + E) * (1 + E) = 1 := by
    calc
      (1 + E) * (1 + E) = 1 + (E + E) + E * E := by
        simp only [add_mul, mul_add, one_mul, mul_one, add_assoc]
      _ = 1 := by
        rw [hE2, add_zero]
        have hEE : E + E = 0 := by
          ext x y
          exact CharTwo.add_self_eq_zero (E x y)
        rw [hEE, add_zero]
  rw [hmul]
  rfl

/-- Explicit root-subgroup action `g(t) · f₀ = f₀ + t · minor2 + t² · f₂` in char 2. -/
theorem slAct_E21_f0 {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : 4 ≤ m) (t : K) :
    slRepQuad K m (rootSubgroupE21 hm t) (f0Quad K m hm) =
      f0Quad K m hm + t • minor2Quad K m hm + (t ^ 2) • f2Quad K m hm := by
  set g := rootSubgroupE21 hm t
  set i : Fin m := ⟨m - 2, by omega⟩
  set j : Fin m := ⟨m - 1, by omega⟩
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  ext Z
  have hginv : (g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) = g := rootSubgroupE21_inv_char2 hm t
  change (((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) * Z.1 *
      (g : Matrix (Fin m) (Fin m) K)) i i0 *
    (((g⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) * Z.1 *
      (g : Matrix (Fin m) (Fin m) K)) j i0 =
    Z.1 i i0 * Z.1 j i0 + t * (Z.1 i i0 * Z.1 j i1 + Z.1 i i1 * Z.1 j i0) +
      t ^ 2 * (Z.1 i i1 * Z.1 j i1)
  rw [hginv]
  have hge : ∀ x y : Fin m, (g : Matrix (Fin m) (Fin m) K) x y =
      (1 : Matrix (Fin m) (Fin m) K) x y + (if x = i1 ∧ y = i0 then t else 0) :=
    fun x y => by rw [rootSubgroupE21_coe]; rfl
  have hleft : ∀ (a : Fin m) (ha : a ≠ i1) (q : Fin m),
      ((g : Matrix (Fin m) (Fin m) K) * Z.1) a q = Z.1 a q := by
    intro a ha q
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · rw [hge a a]; simp [ha]
    · intro k _ hka
      rw [hge a k]; simp [Ne.symm hka, ha]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  have hright : ∀ (M : Matrix (Fin m) (Fin m) K) (a : Fin m),
      (M * (g : Matrix (Fin m) (Fin m) K)) a i0 = M a i0 + t * M a i1 := by
    intro M a
    rw [Matrix.mul_apply]
    have h01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
    have hsum : ∑ k : Fin m, M a k * (g : Matrix (Fin m) (Fin m) K) k i0 =
        ∑ k ∈ ({i0, i1} : Finset (Fin m)), M a k * (g : Matrix (Fin m) (Fin m) K) k i0 := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hge k i0]; simp [hk.1, hk.2]
    rw [hsum, Finset.sum_pair h01, hge i0 i0, hge i1 i0]
    simp [h01, h01.symm, mul_comm (M a i1) t]
  have hi1 : i ≠ i1 := by intro h; simp [i, i1, Fin.ext_iff] at h; omega
  have hj1 : j ≠ i1 := by intro h; simp [j, i1, Fin.ext_iff] at h; omega
  rw [hright, hright, hleft i hi1, hleft i hi1, hleft j hj1, hleft j hj1]
  ring

/-- `ex:nonsplit` (`SL_m(K)`-equivariant form): over any characteristic-2 field with an element
`s ∉ {0, 1}`, any `SL_m(K)`-equivariant linear map `π : QuadCone K m →ₗ[K] V` killing `f₀`
necessarily kills the nonzero highest vector `minor2`. -/
theorem ex_nonsplit_sl_m {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : 4 ≤ m)
    (hs : ∃ s : K, s ≠ 0 ∧ s ≠ 1)
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Matrix.SpecialLinearGroup (Fin m) K →* (V →ₗ[K] V))
    (π : QuadCone K m →ₗ[K] V)
    (hπ : ∀ g f, π (slRepQuad K m g f) = ρ g (π f))
    (hf0 : π (f0Quad K m hm) = 0) :
    π (minor2Quad K m hm) = 0 := by
  rcases hs with ⟨s, hs0, hs1⟩
  have hact : ∀ t : K, t • π (minor2Quad K m hm) + (t ^ 2) • π (f2Quad K m hm) = 0 := by
    intro t
    have h1 := hπ (rootSubgroupE21 hm t) (f0Quad K m hm)
    rw [hf0, map_zero, slAct_E21_f0 hm t, map_add, map_add, map_smul, map_smul, hf0, zero_add] at h1
    exact h1
  have h1 := hact 1
  simp only [one_smul, one_pow] at h1
  have hf2 : π (f2Quad K m hm) = π (minor2Quad K m hm) := by
    have := eq_neg_of_add_eq_zero_right h1
    have hneg : -(π (minor2Quad K m hm)) = π (minor2Quad K m hm) := by
      rw [← neg_one_smul K, CharTwo.neg_eq, one_smul]
    rw [hneg] at this
    exact this
  have hs_eq := hact s
  rw [hf2, ← add_smul] at hs_eq
  have hcoeff : s + s ^ 2 ≠ 0 := by
    intro hzero
    have hfac : s * (1 + s) = 0 := by
      calc
        s * (1 + s) = s + s ^ 2 := by ring
        _ = 0 := hzero
    rcases mul_eq_zero.mp hfac with rfl | h1s
    · exact hs0 rfl
    · have : s = 1 := by
        have := eq_neg_of_add_eq_zero_right h1s
        rwa [CharTwo.neg_eq] at this
      exact hs1 this
  exact (smul_eq_zero.mp hs_eq).resolve_left hcoeff

/-- Infinite-field specialization of `ex_nonsplit_sl_m`. -/
theorem ex_nonsplit_sl_m_infinite {K : Type*} [Field K] [CharP K 2] [Infinite K]
    {m : ℕ} (hm : 4 ≤ m)
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Matrix.SpecialLinearGroup (Fin m) K →* (V →ₗ[K] V))
    (π : QuadCone K m →ₗ[K] V)
    (hπ : ∀ g f, π (slRepQuad K m g f) = ρ g (π f))
    (hf0 : π (f0Quad K m hm) = 0) :
    π (minor2Quad K m hm) = 0 := by
  classical
  have hs : ∃ s : K, s ≠ 0 ∧ s ≠ 1 := by
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    exact ⟨s, hs.1, hs.2⟩
  exact ex_nonsplit_sl_m hm hs ρ π hπ hf0

/-- Diagonal torus element `diag(t_0, …, t_{m-1}) ∈ SL_m(K)`. -/
def diagSL {K : Type*} [Field K] {m : ℕ} (t : Fin m → Kˣ) (ht : ∏ i, t i = 1) :
    Matrix.SpecialLinearGroup (Fin m) K :=
  ⟨Matrix.diagonal (fun i => (t i : K)), by
    rw [Matrix.det_diagonal]
    have hprod : (∏ i, (t i : K)) = ((∏ i, t i : Kˣ) : K) :=
      (map_prod (Units.coeHom K) t Finset.univ).symm
    rw [hprod, ht, Units.val_one]⟩

private lemma diagSL_inv {K : Type*} [Field K] {m : ℕ} (t : Fin m → Kˣ) (ht : ∏ i, t i = 1) :
    ((diagSL t ht)⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) =
      diagSL (fun i => (t i)⁻¹) (by rw [Finset.prod_inv_distrib, ht, inv_one]) := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext a b
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [diagSL, Matrix.diagonal_mul_diagonal, Units.mul_inv, Matrix.diagonal_one]
  rfl

/-- Torus character `λ + α₁` of `f₀ = z_{m-2, 0} z_{m-1, 0}`. -/
def wt_f0 {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m) (t : Fin m → Kˣ) : K :=
  (((t ⟨m - 2, by omega⟩)⁻¹ : Kˣ) : K) * (t ⟨0, by omega⟩ : K) *
    ((((t ⟨m - 1, by omega⟩)⁻¹ : Kˣ) : K) * (t ⟨0, by omega⟩ : K))

/-- Torus character `λ = ω₂ + ω_{m-2}` of `minor2 = z_{m-2, 0} z_{m-1, 1} + z_{m-2, 1} z_{m-1, 0}`. -/
def wt_minor2 {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m) (t : Fin m → Kˣ) : K :=
  (((t ⟨m - 2, by omega⟩)⁻¹ : Kˣ) : K) * (t ⟨0, by omega⟩ : K) *
    ((((t ⟨m - 1, by omega⟩)⁻¹ : Kˣ) : K) * (t ⟨1, by omega⟩ : K))

/-- `f₀` is a torus weight vector of weight `λ + α₁`. -/
theorem slRepQuad_diag_f0 {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m)
    (t : Fin m → Kˣ) (ht : ∏ i, t i = 1) :
    slRepQuad K m (diagSL t ht) (f0Quad K m hm) = wt_f0 hm t • f0Quad K m hm := by
  ext Z
  have hinv := diagSL_inv t ht
  change ((((diagSL t ht)⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      Z.1 * (diagSL t ht : Matrix (Fin m) (Fin m) K)) ⟨m - 2, by omega⟩ ⟨0, by omega⟩ *
    ((((diagSL t ht)⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      Z.1 * (diagSL t ht : Matrix (Fin m) (Fin m) K)) ⟨m - 1, by omega⟩ ⟨0, by omega⟩ =
    wt_f0 hm t * (Z.1 ⟨m - 2, by omega⟩ ⟨0, by omega⟩ * Z.1 ⟨m - 1, by omega⟩ ⟨0, by omega⟩)
  rw [hinv]
  simp only [diagSL, Matrix.diagonal_mul, Matrix.mul_diagonal, wt_f0]
  ring

/-- `minor2` is a torus weight vector of weight `λ = ω₂ + ω_{m-2}`. -/
theorem slRepQuad_diag_minor2 {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m)
    (t : Fin m → Kˣ) (ht : ∏ i, t i = 1) :
    slRepQuad K m (diagSL t ht) (minor2Quad K m hm) = wt_minor2 hm t • minor2Quad K m hm := by
  ext Z
  have hinv := diagSL_inv t ht
  change ((((diagSL t ht)⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      Z.1 * (diagSL t ht : Matrix (Fin m) (Fin m) K)) ⟨m - 2, by omega⟩ ⟨0, by omega⟩ *
    ((((diagSL t ht)⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      Z.1 * (diagSL t ht : Matrix (Fin m) (Fin m) K)) ⟨m - 1, by omega⟩ ⟨1, by omega⟩ +
    ((((diagSL t ht)⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      Z.1 * (diagSL t ht : Matrix (Fin m) (Fin m) K)) ⟨m - 2, by omega⟩ ⟨1, by omega⟩ *
    ((((diagSL t ht)⁻¹ : Matrix.SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      Z.1 * (diagSL t ht : Matrix (Fin m) (Fin m) K)) ⟨m - 1, by omega⟩ ⟨0, by omega⟩ =
    wt_minor2 hm t * (Z.1 ⟨m - 2, by omega⟩ ⟨0, by omega⟩ * Z.1 ⟨m - 1, by omega⟩ ⟨1, by omega⟩ +
      Z.1 ⟨m - 2, by omega⟩ ⟨1, by omega⟩ * Z.1 ⟨m - 1, by omega⟩ ⟨0, by omega⟩)
  rw [hinv]
  simp only [diagSL, Matrix.diagonal_mul, Matrix.mul_diagonal, wt_minor2]
  ring

/-- Torus-weight obstruction (`ex:nonsplit`): if `V` has trivial `λ + α₁` torus weight space
(e.g. `V = ∇(ω₂ + ω_{m-2})`), then EVERY `SL_m(K)`-equivariant map `π : QuadCone K m →ₗ[K] V`
kills `minor2`. -/
theorem ex_nonsplit_sl_m_torus_weight {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : 4 ≤ m)
    (hs : ∃ s : K, s ≠ 0 ∧ s ≠ 1)
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Matrix.SpecialLinearGroup (Fin m) K →* (V →ₗ[K] V))
    (hwt : ∀ v : V,
      (∀ (t : Fin m → Kˣ) (ht : ∏ i, t i = 1), ρ (diagSL t ht) v = wt_f0 hm t • v) → v = 0)
    (π : QuadCone K m →ₗ[K] V)
    (hπ : ∀ g f, π (slRepQuad K m g f) = ρ g (π f)) :
    π (minor2Quad K m hm) = 0 := by
  have hf0 : π (f0Quad K m hm) = 0 := by
    refine hwt (π (f0Quad K m hm)) fun t ht => ?_
    rw [← hπ (diagSL t ht) (f0Quad K m hm), slRepQuad_diag_f0 hm t ht, map_smul]
  exact ex_nonsplit_sl_m hm hs ρ π hπ hf0

/-- Non-splitting corollary: no `SL_m(K)`-equivariant retraction exists onto any `SL_m(K)`-submodule
`W ≤ QuadCone K m` containing `minor2` whose `λ + α₁` torus weight space is zero. -/
theorem no_equivariant_retraction_sl_m {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : 4 ≤ m)
    (hs : ∃ s : K, s ≠ 0 ∧ s ≠ 1)
    (W : Submodule K (QuadCone K m))
    (hW_inv : ∀ g (w : W), slRepQuad K m g w.1 ∈ W)
    (hW_min : minor2Quad K m hm ∈ W)
    (hW_wt : ∀ w : W,
      (∀ (t : Fin m → Kˣ) (ht : ∏ i, t i = 1),
        slRepQuad K m (diagSL t ht) w.1 = wt_f0 hm t • w.1) → w = 0) :
    ¬∃ π : QuadCone K m →ₗ[K] W,
      (∀ g f, (π (slRepQuad K m g f)).1 = slRepQuad K m g (π f).1) ∧
      (∀ w : W, π w.1 = w) := by
  rintro ⟨π, hπ_eq, hπ_ret⟩
  let ρ : Matrix.SpecialLinearGroup (Fin m) K →* (W →ₗ[K] W) :=
    { toFun := fun g =>
        { toFun := fun w => ⟨slRepQuad K m g w.1, hW_inv g w⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      map_one' := by ext w Z; exact congrArg (fun f : QuadCone K m => f.1 Z) (by simp)
      map_mul' := fun g h => by
        ext w Z
        exact congrArg (fun f : QuadCone K m => f.1 Z) (by simp) }
  have hzero : π (minor2Quad K m hm) = 0 := by
    refine ex_nonsplit_sl_m_torus_weight (V := ↥W) hm hs ρ ?_ π ?_
    · intro w hw
      refine hW_wt w fun t ht => congrArg Subtype.val (hw t ht)
    · intro g f
      exact Subtype.ext (hπ_eq g f)
  have hret : π (minor2Quad K m hm) = ⟨minor2Quad K m hm, hW_min⟩ :=
    hπ_ret ⟨minor2Quad K m hm, hW_min⟩
  rw [hret] at hzero
  exact minor2_ne_zero K m hm (congrArg Subtype.val hzero)

/-! #### Characteristic-2 Lie/derivation version of `ex:nonsplit` (valid over EVERY char-2 field, including `𝔽₂`) -/

/-- The defining ideal of the scheme `𝒩_{SL_m}` in `K[z_{a,b}]`, generated by entries of `Z²`
and `trace(Z)`. -/
noncomputable def idealN_sl (K : Type*) [Field K] (m : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin m) K) :=
  Ideal.span
    ({p | ∃ a b : Fin m, p = ∑ k : Fin m, MvPolynomial.X (a, k) * MvPolynomial.X (k, b)} ∪
      {∑ k : Fin m, MvPolynomial.X (k, k)})

/-- Coordinate ring `K[𝒩_{SL_m}] = K[z_{a,b}] / (Z² = 0, trace Z = 0)`. -/
abbrev CoordRingN_sl (K : Type*) [Field K] (m : ℕ) :=
  MvPolynomial (Fin m × Fin m) K ⧸ idealN_sl K m

/-- The matrix Lie derivation `ad(E_{1,0})` on `K[z_{a,b}]` sending
`z_{a,b} ↦ (Z E_{1,0} - E_{1,0} Z)_{a,b}`. -/
noncomputable def E21_derivPoly (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) :
    Derivation K (MvPolynomial (Fin m × Fin m) K) (MvPolynomial (Fin m × Fin m) K) :=
  MvPolynomial.mkDerivation K fun p =>
    (if p.2 = ⟨0, by omega⟩ then MvPolynomial.X (p.1, ⟨1, by omega⟩) else 0) -
      (if p.1 = ⟨1, by omega⟩ then MvPolynomial.X (⟨0, by omega⟩, p.2) else 0)

private lemma E21_derivPoly_maps_ideal {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m)
    {p : MvPolynomial (Fin m × Fin m) K} (hp : p ∈ idealN_sl K m) :
    E21_derivPoly K m hm p ∈ idealN_sl K m := by
  set D := E21_derivPoly K m hm
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have hgen_sq : ∀ a b : Fin m,
      ∑ k : Fin m, MvPolynomial.X (a, k) * MvPolynomial.X (k, b) ∈ idealN_sl K m :=
    fun a b => Ideal.subset_span (Or.inl ⟨a, b, rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro q (⟨a, b, rfl⟩ | rfl)
    · have hcalc : D (∑ k : Fin m, MvPolynomial.X (a, k) * MvPolynomial.X (k, b)) =
          (if b = ⟨0, by omega⟩ then
            ∑ k : Fin m, MvPolynomial.X (a, k) * MvPolynomial.X (k, ⟨1, by omega⟩) else 0) -
          (if a = ⟨1, by omega⟩ then
            ∑ k : Fin m, MvPolynomial.X (⟨0, by omega⟩, k) * MvPolynomial.X (k, b) else 0) := by
        rw [map_sum]
        have hterm : ∀ k : Fin m,
            D (MvPolynomial.X (a, k) * MvPolynomial.X (k, b)) =
              ((if b = ⟨0, by omega⟩ then
                  MvPolynomial.X (a, k) * MvPolynomial.X (k, ⟨1, by omega⟩) else 0) -
                (if a = ⟨1, by omega⟩ then
                  MvPolynomial.X (⟨0, by omega⟩, k) * MvPolynomial.X (k, b) else 0)) +
              ((if k = ⟨0, by omega⟩ then
                  MvPolynomial.X (a, ⟨1, by omega⟩) * MvPolynomial.X (⟨0, by omega⟩, b) else 0) -
                (if k = ⟨1, by omega⟩ then
                  MvPolynomial.X (a, ⟨1, by omega⟩) * MvPolynomial.X (⟨0, by omega⟩, b) else 0)) := by
          intro k
          rw [D.leibniz]
          simp only [D, E21_derivPoly, MvPolynomial.mkDerivation_X, smul_eq_mul]
          by_cases hk0 : k = ⟨0, by omega⟩
          · subst hk0
            by_cases hb0 : b = ⟨0, by omega⟩ <;> by_cases ha1 : a = ⟨1, by omega⟩ <;>
              simp [hb0, ha1, h01] <;> ring
          · by_cases hk1 : k = ⟨1, by omega⟩
            · subst hk1
              by_cases hb0 : b = ⟨0, by omega⟩ <;> by_cases ha1 : a = ⟨1, by omega⟩ <;>
                simp [hb0, ha1, h01.symm] <;> ring
            · by_cases hb0 : b = ⟨0, by omega⟩ <;> by_cases ha1 : a = ⟨1, by omega⟩ <;>
                simp [hk0, hk1, hb0, ha1] <;> ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        have hcancel :
            (∑ k : Fin m, if k = ⟨0, by omega⟩ then
              (MvPolynomial.X (a, ⟨1, by omega⟩) : MvPolynomial (Fin m × Fin m) K) *
                MvPolynomial.X (⟨0, by omega⟩, b) else 0) -
            (∑ k : Fin m, if k = ⟨1, by omega⟩ then
              (MvPolynomial.X (a, ⟨1, by omega⟩) : MvPolynomial (Fin m × Fin m) K) *
                MvPolynomial.X (⟨0, by omega⟩, b) else 0) = 0 := by
          simp [Finset.sum_ite_eq']
        rw [hcancel, add_zero]
        by_cases hb0 : b = ⟨0, by omega⟩ <;> by_cases ha1 : a = ⟨1, by omega⟩ <;> simp [hb0, ha1]
      rw [hcalc]
      refine Ideal.sub_mem _ ?_ ?_
      · by_cases hb0 : b = ⟨0, by omega⟩
        · simp [hb0, hgen_sq]
        · simp [hb0]
      · by_cases ha1 : a = ⟨1, by omega⟩
        · simp [ha1, hgen_sq]
        · simp [ha1]
    · have htr0 : D (∑ k : Fin m, MvPolynomial.X (k, k)) = 0 := by
        rw [map_sum]
        have hterm : ∀ k : Fin m, D (MvPolynomial.X (k, k)) =
            (if k = ⟨0, by omega⟩ then MvPolynomial.X (⟨0, by omega⟩, ⟨1, by omega⟩) else 0) -
              (if k = ⟨1, by omega⟩ then MvPolynomial.X (⟨0, by omega⟩, ⟨1, by omega⟩) else 0) := by
          intro k
          simp only [D, E21_derivPoly, MvPolynomial.mkDerivation_X]
          by_cases hk0 : k = ⟨0, by omega⟩
          · subst hk0; simp [h01]
          · by_cases hk1 : k = ⟨1, by omega⟩
            · subst hk1; simp [h01.symm]
            · simp [hk0, hk1]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_ite_eq']
      rw [htr0]
      exact Ideal.zero_mem _
  · simp [map_zero]
  · intro x y _ _ hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy
  · intro r x hx ih
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ r ih) (Ideal.mul_mem_right (D r) _ hx)

/-- The descended Lie derivation `ad(E_{1,0})` on the coordinate ring `CoordRingN_sl K m`. -/
noncomputable def E21_derivCoord (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) :
    CoordRingN_sl K m →ₗ[K] CoordRingN_sl K m :=
  Submodule.liftQ ((idealN_sl K m).restrictScalars K)
    ((Ideal.Quotient.mkₐ K (idealN_sl K m)).toLinearMap.comp (E21_derivPoly K m hm).toLinearMap)
    (fun p hp => by
      change Ideal.Quotient.mk (idealN_sl K m) (E21_derivPoly K m hm p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact E21_derivPoly_maps_ideal hm hp)

private lemma E21_derivCoord_mk {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m)
    (P : MvPolynomial (Fin m × Fin m) K) :
    E21_derivCoord K m hm (Ideal.Quotient.mk (idealN_sl K m) P) =
      Ideal.Quotient.mk (idealN_sl K m) (E21_derivPoly K m hm P) :=
  Submodule.liftQ_apply ((idealN_sl K m).restrictScalars K)
    ((Ideal.Quotient.mkₐ K (idealN_sl K m)).toLinearMap.comp (E21_derivPoly K m hm).toLinearMap) P

/-- Coordinate ring element `f₀ = z_{m-2, 0} z_{m-1, 0}` in `CoordRingN_sl K m`. -/
noncomputable def f0Coord (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) : CoordRingN_sl K m :=
  Ideal.Quotient.mk (idealN_sl K m)
    (MvPolynomial.X (⟨m - 2, by omega⟩, ⟨0, by omega⟩) *
      MvPolynomial.X (⟨m - 1, by omega⟩, ⟨0, by omega⟩))

/-- Coordinate ring element `minor2 = z_{m-2, 0} z_{m-1, 1} + z_{m-2, 1} z_{m-1, 0}` in `CoordRingN_sl K m`. -/
noncomputable def minor2Coord (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) : CoordRingN_sl K m :=
  Ideal.Quotient.mk (idealN_sl K m)
    (MvPolynomial.X (⟨m - 2, by omega⟩, ⟨0, by omega⟩) *
        MvPolynomial.X (⟨m - 1, by omega⟩, ⟨1, by omega⟩) +
      MvPolynomial.X (⟨m - 2, by omega⟩, ⟨1, by omega⟩) *
        MvPolynomial.X (⟨m - 1, by omega⟩, ⟨0, by omega⟩))

/-- Verbatim identity `E_{21} · (z_{i1} z_{j1}) = z_{i1} z_{j2} + z_{i2} z_{j1}` in `CoordRingN_sl K m`
(valid over EVERY field of char 2, including `𝔽₂`). -/
theorem E21_deriv_f0_eq_minor2 {K : Type*} [Field K] {m : ℕ} (hm : 4 ≤ m) :
    E21_derivCoord K m hm (f0Coord K m hm) = minor2Coord K m hm := by
  have hpoly : E21_derivPoly K m hm
      (MvPolynomial.X (⟨m - 2, by omega⟩, ⟨0, by omega⟩) *
        MvPolynomial.X (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) =
      MvPolynomial.X (⟨m - 2, by omega⟩, ⟨0, by omega⟩) *
          MvPolynomial.X (⟨m - 1, by omega⟩, ⟨1, by omega⟩) +
        MvPolynomial.X (⟨m - 2, by omega⟩, ⟨1, by omega⟩) *
          MvPolynomial.X (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := by
    rw [(E21_derivPoly K m hm).leibniz]
    simp only [E21_derivPoly, MvPolynomial.mkDerivation_X, smul_eq_mul]
    have hi : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; omega
    have hj : (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; omega
    simp only [ite_true, ite_eq_right hi, ite_eq_right hj, sub_zero]
    ring
  rw [f0Coord, E21_derivCoord_mk, hpoly]
  rfl

/-- `minor2Coord` is nonzero in `CoordRingN_sl K m` over every field `K`. -/
theorem minor2Coord_ne_zero (K : Type*) [Field K] (m : ℕ) (hm : 4 ≤ m) :
    minor2Coord K m hm ≠ 0 := by
  let ev : MvPolynomial (Fin m × Fin m) K →ₐ[K] K :=
    MvPolynomial.aeval fun p => (witnessN_sl K m hm).1 p.1 p.2
  have hker : idealN_sl K m ≤ RingHom.ker ev.toRingHom := by
    rw [idealN_sl, Ideal.span_le]
    rintro q (⟨a, b, rfl⟩ | rfl)
    · change ev (∑ k : Fin m, MvPolynomial.X (a, k) * MvPolynomial.X (k, b)) = 0
      simp only [ev, map_sum, map_mul, MvPolynomial.aeval_X]
      have hsq := congrFun (congrFun (witnessN_sl K m hm).2.1 a) b
      rw [sq, Matrix.mul_apply, Matrix.zero_apply] at hsq
      exact hsq
    · change ev (∑ k : Fin m, MvPolynomial.X (k, k)) = 0
      simp only [ev, map_sum, MvPolynomial.aeval_X]
      exact (witnessN_sl K m hm).2.2
  intro hzero
  have hmem :
      MvPolynomial.X (⟨m - 2, by omega⟩, ⟨0, by omega⟩) *
          MvPolynomial.X (⟨m - 1, by omega⟩, ⟨1, by omega⟩) +
        MvPolynomial.X (⟨m - 2, by omega⟩, ⟨1, by omega⟩) *
          MvPolynomial.X (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ∈ idealN_sl K m :=
    Ideal.Quotient.eq_zero_iff_mem.mp hzero
  have hev0 : ev _ = 0 := hker hmem
  have hev1 : ev (MvPolynomial.X (⟨m - 2, by omega⟩, ⟨0, by omega⟩) *
        MvPolynomial.X (⟨m - 1, by omega⟩, ⟨1, by omega⟩) +
      MvPolynomial.X (⟨m - 2, by omega⟩, ⟨1, by omega⟩) *
        MvPolynomial.X (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) = 1 := by
    simp only [ev, map_add, map_mul, MvPolynomial.aeval_X]
    exact minor2Fun_witness hm
  rw [hev1] at hev0
  exact one_ne_zero hev0

/-- Lie-equivariant form of `ex:nonsplit`, valid over EVERY field of char 2 (including `𝔽₂`):
any linear map `π : CoordRingN_sl K m →ₗ[K] V` equivariant for `ad(E_{1,0})` that kills `f₀`
necessarily kills the nonzero vector `minor2`. -/
theorem ex_nonsplit_lie_char2 {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : 4 ≤ m)
    {V : Type*} [AddCommGroup V] [Module K V]
    (E21_V : V →ₗ[K] V)
    (π : CoordRingN_sl K m →ₗ[K] V)
    (hπ : ∀ f, π (E21_derivCoord K m hm f) = E21_V (π f))
    (hf0 : π (f0Coord K m hm) = 0) :
    π (minor2Coord K m hm) = 0 := by
  rw [← E21_deriv_f0_eq_minor2 hm, hπ, hf0, map_zero]

end ExNonsplit

/-!
## Section 2: `cor:minimal` — Minimal Scalar Relations & Power-of-Two Cutoff
-/

section CorMinimal

/-! #### Part 2.1: Mod-2 Lucas Identities and Binary Reduction -/

private lemma choose_two_mul_mod_two (n : ℕ) :
    (∀ k, Nat.choose (2 * n) (2 * k) % 2 = Nat.choose n k % 2) ∧
    (∀ k, Nat.choose (2 * n) (2 * k + 1) % 2 = 0) := by
  induction n with
  | zero =>
    constructor
    · intro k
      cases k with
      | zero => simp
      | succ k =>
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, Nat.choose_zero_succ]
        simp
    · intro k; simp
  | succ n ih =>
    rcases ih with ⟨ihe, iho⟩
    have hodd : ∀ k, Nat.choose (2 * n + 1) (2 * k) % 2 = Nat.choose n k % 2 := by
      intro k
      cases k with
      | zero => simp
      | succ k =>
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]
        have he := ihe (k + 1)
        have ho := iho k
        rw [h1] at he
        omega
    have hodd' : ∀ k, Nat.choose (2 * n + 1) (2 * k + 1) % 2 = Nat.choose n k % 2 := by
      intro k
      rw [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      have he := ihe k
      have ho := iho k
      omega
    constructor
    · intro k
      cases k with
      | zero => simp
      | succ k =>
        have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ (2 * n + 1) (2 * k + 1), Nat.choose_succ_succ n k]
        simp only [Nat.succ_eq_add_one]
        have ha := hodd' k
        have hb := hodd (k + 1)
        rw [h2] at hb
        omega
    · intro k
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h1, Nat.choose_succ_succ (2 * n + 1) (2 * k)]
      simp only [Nat.succ_eq_add_one]
      have ha := hodd k
      have hb := hodd' k
      omega

private lemma choose_two_mul_succ_two_mul_mod_two (n k : ℕ) :
    Nat.choose (2 * n + 1) (2 * k) % 2 = Nat.choose n k % 2 := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have he := (choose_two_mul_mod_two n).1 (k + 1)
    have ho := (choose_two_mul_mod_two n).2 k
    rw [h1] at he
    omega

/-- Key mod-2 Lucas identity for lowest set bit: `choose (2^a * (2m + 1)) (2^a)` is odd. -/
theorem choose_add_pow_two_mod_two (a m : ℕ) :
    Nat.choose (2 ^ a * (2 * m + 1)) (2 ^ a) % 2 = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : 2 ^ (a + 1) * (2 * m + 1) = 2 * (2 ^ a * (2 * m + 1)) := by ring
    have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    rw [h1, h2, (choose_two_mul_mod_two _).1]
    exact ih

/-- `choose (2 * 2^r - 1) (2^r)` is odd for every `r : ℕ`. -/
theorem choose_two_mul_pow_two_sub_one_mod_two (r : ℕ) :
    Nat.choose (2 * 2 ^ r - 1) (2 ^ r) % 2 = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h1 : 2 * 2 ^ (r + 1) - 1 = 2 * (2 * 2 ^ r - 1) + 1 := by
      rw [pow_succ]; omega
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    rw [h1, h2, choose_two_mul_succ_two_mul_mod_two]
    exact ih

/-- `choose (2^r + j - 1) j` is even for every `r : ℕ` and `0 < j < 2^r`. -/
theorem choose_pow_two_add_sub_one_mod_two (r : ℕ) :
    ∀ j, 0 < j → j < 2 ^ r → Nat.choose (2 ^ r + j - 1) j % 2 = 0 := by
  induction r with
  | zero =>
    intro j hj0 hj1; omega
  | succ r ih =>
    intro j hj0 hj1
    rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
    · have hq0 : 0 < q := by omega
      have hq1 : q < 2 ^ r := by rw [pow_succ] at hj1; omega
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h1 : 2 ^ (r + 1) + 2 * q - 1 = 2 * (2 ^ r + q - 1) + 1 := by
        rw [pow_succ]; omega
      rw [h1, choose_two_mul_succ_two_mul_mod_two]
      exact ih q hq0 hq1
    · have h1 : 2 ^ (r + 1) + (2 * q + 1) - 1 = 2 * (2 ^ r + q) := by
        rw [pow_succ]; omega
      rw [h1]
      exact (choose_two_mul_mod_two _).2 q

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ a m : ℕ, k = 2 ^ a * (2 * m + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · have hq1 : 1 ≤ q := by omega
      have hqlt : q < 2 * q := by omega
      obtain ⟨a, m, hqm⟩ := ih q hqlt hq1
      refine ⟨a + 1, m, ?_⟩
      rw [hqm, pow_succ]; ring
    · exact ⟨0, q, by ring⟩

/-- Binary reduction (`cor:minimal`): in any commutative `K`-algebra `R` (char 2), if `C : ℕ → R`
satisfies `C 0 = 1` and `C i * C j = choose (i + j) i * C (i + j)`, then the ideal generated by
`{C k | 1 ≤ k ≤ n}` equals the ideal generated by the power-of-two elements `{C (2^r) | 1 ≤ 2^r ≤ n}`. -/
theorem lucas_binary_reduction {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R]
    (C : ℕ → R) (_hC0 : C 0 = 1)
    (hCmul : ∀ i j, C i * C j = (Nat.choose (i + j) i : R) * C (i + j))
    (n : ℕ) :
    Ideal.span {x : R | ∃ k, 1 ≤ k ∧ k ≤ n ∧ x = C k} =
      Ideal.span {x : R | ∃ r, 1 ≤ 2 ^ r ∧ 2 ^ r ≤ n ∧ x = C (2 ^ r)} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨k, hk1, hkn, rfl⟩
    obtain ⟨a, m, rfl⟩ := exists_two_pow_mul_odd k hk1
    have ha_le : 2 ^ a ≤ n := by
      calc
        2 ^ a = 2 ^ a * 1 := (mul_one _).symm
        _ ≤ 2 ^ a * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n := hkn
    have hmem : C (2 ^ a) ∈ Ideal.span {x : R | ∃ r, 1 ≤ 2 ^ r ∧ 2 ^ r ≤ n ∧ x = C (2 ^ r)} :=
      Ideal.subset_span ⟨a, Nat.one_le_two_pow, ha_le, rfl⟩
    set b := 2 ^ a * (2 * m)
    have hsum : 2 ^ a + b = 2 ^ a * (2 * m + 1) := by dsimp [b]; ring
    have hmul := hCmul (2 ^ a) b
    rw [hsum] at hmul
    have hodd : (Nat.choose (2 ^ a * (2 * m + 1)) (2 ^ a) : R) = 1 :=
      natCast_eq_one_of_mod_two_eq_one (K := K) (choose_add_pow_two_mod_two a m)
    rw [hodd, one_mul] at hmul
    rw [← hmul]
    exact Ideal.mul_mem_right (C b) _ hmem
  · refine Ideal.span_mono ?_
    rintro x ⟨r, h1, h2, rfl⟩
    exact ⟨2 ^ r, h1, h2, rfl⟩

/-! #### Part 2.2: Cutoff Inclusion-Exclusion -/

/-- Exact characteristic-2 inclusion-exclusion identity for `s`-subsets meeting a fixed set `F`
of size `n - s + 1 < s` when `s ≤ n < 2s - 1`. -/
theorem cutoff_inclusion_exclusion {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R]
    {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) (hn : n < 2 * s - 1)
    (F : Finset (Fin n)) (hF : F.card = n - s + 1)
    (c : Finset (Fin n) → R) (C : ℕ → R)
    (h_contr : ∀ A : Finset (Fin n), A.card ≤ s →
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = s ∧ A ⊆ B), c B =
        c A * C (s - A.card)) :
    ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = s), c B =
      ∑ A ∈ F.powerset.erase ∅, c A * C (s - A.card) := by
  have hF_lt_s : F.card < s := by omega
  have hrhs : ∑ A ∈ F.powerset.erase ∅, c A * C (s - A.card) =
      ∑ A ∈ F.powerset.erase ∅,
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = s ∧ A ⊆ B), c B := by
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAF : A ⊆ F := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA)
    have hA_le : A.card ≤ s := le_trans (Finset.card_le_card hAF) (le_of_lt hF_lt_s)
    exact (h_contr A hA_le).symm
  rw [hrhs]
  have hswap :
      ∑ A ∈ F.powerset.erase ∅,
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = s ∧ A ⊆ B), c B =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = s),
        ∑ A ∈ (F.powerset.erase ∅).filter (fun A => A ⊆ B), c B := by
    have h1 : ∀ A ∈ F.powerset.erase ∅,
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = s ∧ A ⊆ B), c B =
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = s),
          if A ⊆ B then c B else 0 := by
      intro A _
      rw [← Finset.sum_filter]
      congr 1
      ext B
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_filter]
  rw [hswap]
  symm
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBcard : B.card = s := (Finset.mem_filter.mp hB).2
  have hfilter_eq : (F.powerset.erase ∅).filter (fun A => A ⊆ B) = (B ∩ F).powerset.erase ∅ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.subset_inter_iff]
    tauto
  rw [hfilter_eq, Finset.sum_const, nsmul_eq_mul]
  have hne : (B ∩ F).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint B F := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion : (B ∪ F).card = B.card + F.card := Finset.card_union_of_disjoint hdisj
    have hle : (B ∪ F).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hle
    omega
  have hcard_pos : 1 ≤ (B ∩ F).card := Finset.one_le_card.mpr hne
  have hpow_card : ((B ∩ F).powerset.erase ∅).card = 2 ^ (B ∩ F).card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
  have hodd : ((B ∩ F).powerset.erase ∅).card % 2 = 1 := by
    rw [hpow_card]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hcard_pos
    rw [ht, pow_succ]
    have htpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  rw [natCast_eq_one_of_mod_two_eq_one (K := K) hodd, one_mul]

/-- Cutoff membership: whenever `n < 2s - 1`, `C_s` lies in the ideal generated by `{C_j | 1 ≤ j < s}`. -/
theorem cutoff_in_ideal {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R]
    {n s : ℕ} (hs : 1 ≤ s) (hn : n < 2 * s - 1)
    (c : Finset (Fin n) → R) (C : ℕ → R)
    (hCs : C s = ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = s), c B)
    (h_contr : ∀ A : Finset (Fin n), A.card ≤ s →
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = s ∧ A ⊆ B), c B =
        c A * C (s - A.card)) :
    C s ∈ Ideal.span {x : R | ∃ j, 1 ≤ j ∧ j < s ∧ x = C j} := by
  by_cases hsn : s ≤ n
  · set F : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < n - s + 1)
    have hF : F.card = n - s + 1 := by
      have hbij : F.card = (Finset.range (n - s + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro k hk
          have hk' : k < n - s + 1 := Finset.mem_range.mp hk
          refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hCs, cutoff_inclusion_exclusion (K := K) hs hsn hn F hF c C h_contr]
    refine Submodule.sum_mem _ fun A hA => ?_
    have hAne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
    have hAF : A ⊆ F := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
    have hA1 : 1 ≤ A.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hAne)
    have hA_lt : A.card < s := lt_of_le_of_lt (Finset.card_le_card hAF) (by omega)
    have hmem : C (s - A.card) ∈ Ideal.span {x : R | ∃ j, 1 ≤ j ∧ j < s ∧ x = C j} :=
      Ideal.subset_span ⟨s - A.card, by omega, by omega, rfl⟩
    exact Ideal.mul_mem_left _ (c A) hmem
  · have hemp : Finset.univ.filter (fun B : Finset (Fin n) => B.card = s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B _ hB
      have hle : B.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ B
      omega
    rw [hCs, hemp, Finset.sum_empty]
    exact Ideal.zero_mem _

/-- Combined upper bound of `cor:minimal`: if `C` satisfies both the char-2 multiplication law
and the cutoff relation for `n < 2s - 1`, then `{C_k | 1 ≤ k ≤ n}` generates the same ideal as
`{C_{2^r} | 2 * 2^r ≤ n + 1}`. -/
theorem minimal_scalar_relations_reduction {K R : Type*} [Field K] [CharP K 2]
    [CommRing R] [Algebra K R]
    (C : ℕ → R) (hC0 : C 0 = 1)
    (hCmul : ∀ i j, C i * C j = (Nat.choose (i + j) i : R) * C (i + j))
    (n : ℕ)
    (hcutoff : ∀ s, 1 ≤ s → n < 2 * s - 1 →
      C s ∈ Ideal.span {x : R | ∃ j, 1 ≤ j ∧ j < s ∧ x = C j}) :
    Ideal.span {x : R | ∃ k, 1 ≤ k ∧ k ≤ n ∧ x = C k} =
      Ideal.span {x : R | ∃ r, 2 * 2 ^ r ≤ n + 1 ∧ x = C (2 ^ r)} := by
  rw [lucas_binary_reduction (K := K) C hC0 hCmul n]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨r, _, h2r_le, rfl⟩
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hbound : 2 * 2 ^ r ≤ n + 1
      · exact Ideal.subset_span ⟨r, hbound, rfl⟩
      · have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hn_lt : n < 2 * 2 ^ r - 1 := by omega
        have hmem := hcutoff (2 ^ r) hpos hn_lt
        have hsub : Ideal.span {x : R | ∃ j, 1 ≤ j ∧ j < 2 ^ r ∧ x = C j} ≤
            Ideal.span {x : R | ∃ t, 2 * 2 ^ t ≤ n + 1 ∧ x = C (2 ^ t)} := by
          have hred := lucas_binary_reduction (K := K) C hC0 hCmul (2 ^ r - 1)
          have hset : {x : R | ∃ j, 1 ≤ j ∧ j < 2 ^ r ∧ x = C j} =
              {x : R | ∃ j, 1 ≤ j ∧ j ≤ 2 ^ r - 1 ∧ x = C j} := by
            ext y; constructor <;> (rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, h1, by omega, rfl⟩)
          rw [hset, hred, Ideal.span_le]
          rintro y ⟨t, _, ht_le, rfl⟩
          have ht_lt : t < r := by
            by_contra hge
            have hle : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (not_lt.mp hge)
            omega
          exact ih t ht_lt Nat.one_le_two_pow (le_trans ht_le (by omega))
        exact hsub hmem
  · refine Ideal.span_mono ?_
    rintro x ⟨r, hbound, rfl⟩
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    exact ⟨r, hpos, by omega, rfl⟩

/-! #### Part 2.3: Power-of-Two Necessity in `TruncPoly` and Matrix Corollaries -/

/-- The square-zero ideal `(x_0^2, …, x_{m-1}^2)` in `K[x_0, …, x_{m-1}]`. -/
noncomputable def sqZeroIdeal (K : Type*) [Field K] (m : ℕ) :
    Ideal (MvPolynomial (Fin m) K) :=
  Ideal.span (Set.range fun i : Fin m => (MvPolynomial.X i) ^ 2)

/-- The truncated polynomial ring `K[x_0, …, x_{m-1}] / (x_i^2)`. -/
abbrev TruncPoly (K : Type*) [Field K] (m : ℕ) :=
  MvPolynomial (Fin m) K ⧸ sqZeroIdeal K m

/-- Canonical `K`-algebra quotient map `K[x_0, …, x_{m-1}] →ₐ[K] TruncPoly K m`. -/
noncomputable def truncMk (K : Type*) [Field K] (m : ℕ) :
    MvPolynomial (Fin m) K →ₐ[K] TruncPoly K m :=
  Ideal.Quotient.mkₐ K (sqZeroIdeal K m)

/-- Elementary symmetric polynomial `e_j` in `MvPolynomial (Fin m) K`. -/
noncomputable def elemSymmPoly (K : Type*) [CommSemiring K] (m j : ℕ) :
    MvPolynomial (Fin m) K :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ S, MvPolynomial.X i

/-- Elementary symmetric polynomial `e_j` in `TruncPoly K m`. -/
noncomputable def elemSymmTrunc (K : Type*) [Field K] (m j : ℕ) : TruncPoly K m :=
  truncMk K m (elemSymmPoly K m j)

/-- Multi-index indicator `∑ i ∈ S, Finsupp.single i 1` of a subset `S : Finset (Fin m)`. -/
noncomputable def subsetDeg {m : ℕ} (S : Finset (Fin m)) : Fin m →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma subsetDeg_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    subsetDeg S i = if i ∈ S then 1 else 0 := by
  classical
  unfold subsetDeg
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hia : a = i
    · subst hia; simp [ha]
    · simp [hia, Ne.symm hia]

private lemma subsetDeg_injective {m : ℕ} : Function.Injective (@subsetDeg m) := by
  intro S T hST
  ext i
  have hi := congrFun (congrArg DFunLike.coe hST) i
  rw [subsetDeg_apply, subsetDeg_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

private lemma prod_X_eq_monomial_subsetDeg {K : Type*} [CommSemiring K] {m : ℕ}
    (S : Finset (Fin m)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin m) K)) =
      MvPolynomial.monomial (subsetDeg S) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [subsetDeg]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    congr 1
    unfold subsetDeg
    rw [Finset.sum_insert ha]

private lemma coeff_subsetDeg_mul_X_sq {K : Type*} [CommSemiring K] {m : ℕ}
    (S : Finset (Fin m)) (q : MvPolynomial (Fin m) K) (i : Fin m) :
    (q * (MvPolynomial.X i) ^ 2).coeff (subsetDeg S) = 0 := by
  have hX2 : ((MvPolynomial.X i : MvPolynomial (Fin m) K) ^ 2) =
      MvPolynomial.monomial (Finsupp.single i 2) 1 := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  rw [hX2, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have hsum := Finset.mem_antidiagonal.mp hx
    have hi : (subsetDeg S) i = (x.1 + x.2) i := congrArg (fun f : Fin m →₀ ℕ => f i) hsum.symm
    rw [subsetDeg_apply, Finsupp.add_apply, ← h, Finsupp.single_eq_same] at hi
    by_cases hS : i ∈ S
    · simp only [ite_eq_left hS] at hi; omega
    · simp only [ite_eq_right hS] at hi; omega
  · rw [mul_zero]

/-- `K`-linear functional on `MvPolynomial (Fin m) K` summing coefficients of square-free
monomials of degree `s`. -/
noncomputable def sumDegPoly (K : Type*) [Field K] (m s : ℕ) :
    MvPolynomial (Fin m) K →ₗ[K] K where
  toFun p := ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s, p.coeff (subsetDeg S)
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' a p := by simp [Finset.mul_sum]

private lemma sumDegPoly_apply (K : Type*) [Field K] (m s : ℕ) (p : MvPolynomial (Fin m) K) :
    sumDegPoly K m s p =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s, p.coeff (subsetDeg S) :=
  rfl

/-- `K`-linear functional `sumDegS : TruncPoly K m →ₗ[K] K` summing coefficients of square-free
monomials of degree `s`. -/
noncomputable def sumDegS (K : Type*) [Field K] (m s : ℕ) : TruncPoly K m →ₗ[K] K :=
  Submodule.liftQ ((sqZeroIdeal K m).restrictScalars K) (sumDegPoly K m s)
    (fun p hp => by
      change sumDegPoly K m s p = 0
      change p ∈ sqZeroIdeal K m at hp
      rw [sqZeroIdeal, Ideal.mem_span_range_iff_exists_fun] at hp
      rcases hp with ⟨c, rfl⟩
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [sumDegPoly_apply]
      exact Finset.sum_eq_zero fun S _ => coeff_subsetDeg_mul_X_sq S (c i) i)

private lemma sumDegS_mk {K : Type*} [Field K] (m s : ℕ) (P : MvPolynomial (Fin m) K) :
    sumDegS K m s (Ideal.Quotient.mk (sqZeroIdeal K m) P) = sumDegPoly K m s P :=
  Submodule.liftQ_apply ((sqZeroIdeal K m).restrictScalars K) (sumDegPoly K m s) P

/-- On `m = 2 * 2^r - 1` variables, `sumDegS (e_{2^r}) = 1` in char 2. -/
theorem sumDegS_elemSymm_eq_one {K : Type*} [Field K] [CharP K 2] (r : ℕ) :
    sumDegS K (2 * 2 ^ r - 1) (2 ^ r) (elemSymmTrunc K (2 * 2 ^ r - 1) (2 ^ r)) = 1 := by
  set s := 2 ^ r
  set m := 2 * s - 1
  rw [elemSymmTrunc, truncMk, Ideal.Quotient.mkₐ_eq_mk, sumDegS_mk, sumDegPoly_apply, elemSymmPoly]
  have hcoeff : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
      (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard s, ∏ i ∈ T, MvPolynomial.X i :
          MvPolynomial (Fin m) K).coeff (subsetDeg S) = (1 : K) := by
    intro S hS
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single S]
    · rw [prod_X_eq_monomial_subsetDeg, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro T _ hTS
      rw [prod_X_eq_monomial_subsetDeg, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      exact hTS (subsetDeg_injective heq)
    · intro hnot; exact absurd hS hnot
  rw [Finset.sum_congr rfl hcoeff, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact natCast_eq_one_of_mod_two_eq_one (K := K) (choose_two_mul_pow_two_sub_one_mod_two r)

private lemma sumDegPoly_monomial_mul_elemSymm {K : Type*} [Field K] [CharP K 2]
    (r j : ℕ) (hj0 : 0 < j) (hjs : j < 2 ^ r) (d : Fin (2 * 2 ^ r - 1) →₀ ℕ) :
    sumDegPoly K (2 * 2 ^ r - 1) (2 ^ r)
      (MvPolynomial.monomial d 1 * elemSymmPoly K (2 * 2 ^ r - 1) j) = 0 := by
  by_cases hsq : ∃ i : Fin (2 * 2 ^ r - 1), 2 ≤ d i
  · rcases hsq with ⟨i, hi⟩
    have hsplit : d = (d - Finsupp.single i 2) + Finsupp.single i 2 := by
      ext a
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases ha : i = a
      · subst ha; simp; omega
      · simp [ha]
    have hmul : MvPolynomial.monomial d (1 : K) * elemSymmPoly K (2 * 2 ^ r - 1) j =
        (MvPolynomial.monomial (d - Finsupp.single i 2) 1 * elemSymmPoly K (2 * 2 ^ r - 1) j) *
          (MvPolynomial.X i) ^ 2 := by
      have hX2 : ((MvPolynomial.X i : MvPolynomial (Fin (2 * 2 ^ r - 1)) K) ^ 2) =
          MvPolynomial.monomial (Finsupp.single i 2) 1 := by
        rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
      rw [hX2]
      calc
        MvPolynomial.monomial d 1 * elemSymmPoly K (2 * 2 ^ r - 1) j
          = (MvPolynomial.monomial (d - Finsupp.single i 2) 1 *
              MvPolynomial.monomial (Finsupp.single i 2) 1) * elemSymmPoly K (2 * 2 ^ r - 1) j := by
            rw [MvPolynomial.monomial_mul_monomial, one_mul, ← hsplit]
        _ = (MvPolynomial.monomial (d - Finsupp.single i 2) 1 * elemSymmPoly K (2 * 2 ^ r - 1) j) *
              MvPolynomial.monomial (Finsupp.single i 2) 1 := by ring
    rw [hmul, sumDegPoly_apply]
    exact Finset.sum_eq_zero fun S _ => coeff_subsetDeg_mul_X_sq (K := K) S _ i
  · push Not at hsq
    set T : Finset (Fin (2 * 2 ^ r - 1)) := d.support
    have hdT : d = subsetDeg T := by
      ext i
      rw [subsetDeg_apply]
      by_cases hi : i ∈ T
      · rw [ite_eq_left hi]
        have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hlt2 := hsq i
        omega
      · rw [ite_eq_right hi]
        exact Finsupp.notMem_support_iff.mp hi
    rw [hdT]
    simp only [elemSymmPoly, Finset.mul_sum, map_sum]
    have hterm : ∀ U ∈ (Finset.univ : Finset (Fin (2 * 2 ^ r - 1))).powersetCard j,
        sumDegPoly K (2 * 2 ^ r - 1) (2 ^ r)
          (MvPolynomial.monomial (subsetDeg T) 1 * ∏ i ∈ U, MvPolynomial.X i) =
          if Disjoint T U ∧ T.card + j = 2 ^ r then (1 : K) else 0 := by
      intro U hU
      have hUcard : U.card = j := (Finset.mem_powersetCard.mp hU).2
      rw [prod_X_eq_monomial_subsetDeg, MvPolynomial.monomial_mul_monomial, one_mul]
      by_cases hdisj : Disjoint T U
      · have hadd : subsetDeg T + subsetDeg U = subsetDeg (T ∪ U) := by
          ext i
          simp only [Finsupp.add_apply, subsetDeg_apply, Finset.mem_union]
          by_cases hT : i ∈ T <;> by_cases hU' : i ∈ U
          · exact absurd (Finset.disjoint_left.mp hdisj hT) (not_not.mpr hU')
          · simp [hT, hU']
          · simp [hT, hU']
          · simp [hT, hU']
        rw [hadd, sumDegPoly_apply]
        by_cases hcard : T.card + j = 2 ^ r
        · rw [ite_eq_left ⟨hdisj, hcard⟩]
          have hTUcard : (T ∪ U).card = 2 ^ r := by
            rw [Finset.card_union_of_disjoint hdisj, hUcard, hcard]
          rw [Finset.sum_eq_single (T ∪ U)]
          · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
          · intro S _ hS
            rw [MvPolynomial.coeff_monomial, ite_eq_right]
            intro heq
            exact hS (subsetDeg_injective heq.symm)
          · intro hnot
            exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTUcard⟩) hnot
        · rw [ite_eq_right (by tauto)]
          refine Finset.sum_eq_zero fun S hS => ?_
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          have hST : T ∪ U = S := subsetDeg_injective heq
          have h1 : (T ∪ U).card = T.card + j := by
            rw [Finset.card_union_of_disjoint hdisj, hUcard]
          have h2 : S.card = 2 ^ r := (Finset.mem_powersetCard.mp hS).2
          rw [hST, h2] at h1
          exact hcard h1.symm
      · rw [ite_eq_right (by tauto), sumDegPoly_apply]
        refine Finset.sum_eq_zero fun S _ => ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨i, hiT, hiU⟩
        have hi := congrFun (congrArg DFunLike.coe heq) i
        simp only [Finsupp.add_apply, subsetDeg_apply, ite_eq_left hiT, ite_eq_left hiU] at hi
        by_cases hS : i ∈ S
        · rw [ite_eq_left hS] at hi; omega
        · rw [ite_eq_right hS] at hi; omega
    rw [Finset.sum_congr rfl hterm]
    by_cases hcard : T.card + j = 2 ^ r
    · have hfilt :
          ∑ U ∈ (Finset.univ : Finset (Fin (2 * 2 ^ r - 1))).powersetCard j,
            (if Disjoint T U ∧ T.card + j = 2 ^ r then (1 : K) else 0) =
          (((Tᶜ : Finset (Fin (2 * 2 ^ r - 1))).powersetCard j).card : K) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext U
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          hcard, and_true, Finset.subset_compl_iff_disjoint_left]
        tauto
      rw [hfilt, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
      have hsub : 2 * 2 ^ r - 1 - T.card = 2 ^ r + j - 1 := by
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      rw [hsub]
      exact natCast_eq_zero_of_mod_two_eq_zero (K := K)
        (choose_pow_two_add_sub_one_mod_two r j hj0 hjs)
    · refine Finset.sum_eq_zero fun U _ => by simp [hcard]

/-- For `s = 2^r`, `m = 2s - 1`, `0 < j < s`, and every `p : TruncPoly K m`,
`sumDegS (p * e_j) = 0`. -/
theorem sumDegS_mul_elemSymm_eq_zero {K : Type*} [Field K] [CharP K 2]
    (r j : ℕ) (hj0 : 0 < j) (hjs : j < 2 ^ r)
    (p : TruncPoly K (2 * 2 ^ r - 1)) :
    sumDegS K (2 * 2 ^ r - 1) (2 ^ r) (p * elemSymmTrunc K (2 * 2 ^ r - 1) j) = 0 := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [elemSymmTrunc, truncMk, Ideal.Quotient.mkₐ_eq_mk, ← map_mul, sumDegS_mk]
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    have hmul : MvPolynomial.monomial d a * elemSymmPoly K (2 * 2 ^ r - 1) j =
        a • (MvPolynomial.monomial d 1 * elemSymmPoly K (2 * 2 ^ r - 1) j) := by
      have hm1 : MvPolynomial.monomial d a = a • MvPolynomial.monomial d (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm1, smul_mul_assoc]
    rw [hmul, map_smul, sumDegPoly_monomial_mul_elemSymm r j hj0 hjs d, smul_zero]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, map_add, hp₁, hp₂, add_zero]

/-- Necessity of every power-of-two scalar relation (`cor:minimal`):
in `TruncPoly K (2 * 2^r - 1)`, `e_{2^r} ∉ Ideal.span {e_j | 0 < j < 2^r}`. -/
theorem minimal_power_of_two_necessity {K : Type*} [Field K] [CharP K 2] (r : ℕ) :
    elemSymmTrunc K (2 * 2 ^ r - 1) (2 ^ r) ∉
      Ideal.span {x : TruncPoly K (2 * 2 ^ r - 1) |
        ∃ j, 0 < j ∧ j < 2 ^ r ∧ x = elemSymmTrunc K (2 * 2 ^ r - 1) j} := by
  set s := 2 ^ r
  set m := 2 * s - 1
  intro hmem
  have hvanish : ∀ x ∈ Ideal.span {x : TruncPoly K m | ∃ j, 0 < j ∧ j < s ∧ x = elemSymmTrunc K m j},
      ∀ p : TruncPoly K m, sumDegS K m s (p * x) = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, hj0, hjs, rfl⟩ p
      exact sumDegS_mul_elemSymm_eq_zero r j hj0 hjs p
    · intro p; rw [mul_zero, map_zero]
    · intro x y _ _ hx' hy' p
      rw [mul_add, map_add, hx' p, hy' p, add_zero]
    · intro a x _ hx' p
      rw [smul_eq_mul, ← mul_assoc]
      exact hx' (p * a)
  have h0 := hvanish _ hmem 1
  rw [one_mul, sumDegS_elemSymm_eq_one r] at h0
  exact one_ne_zero h0

/-! #### Part 2.4: Explicit Matrix-Equation Corollaries for `GL_n` and `Sp_{2n}` -/

private lemma prod_X_add_C_natDegree_le {R α : Type*} [CommRing R]
    (S : Finset α) (d : α → R) :
    (∏ i ∈ S, (Polynomial.X + Polynomial.C (d i))).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (Polynomial.X + Polynomial.C (d a)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp [Polynomial.natDegree_X_le]
    omega

private lemma prod_X_add_C_coeff {R α : Type*} [CommRing R] [DecidableEq α]
    (S : Finset α) (d : α → R) :
    ∀ k ≤ S.card,
      (∏ i ∈ S, (Polynomial.X + Polynomial.C (d i))).coeff (S.card - k) =
        ∑ T ∈ S.powersetCard k, ∏ i ∈ T, d i := by
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [Finset.card_empty, Nat.le_zero] at hk
    subst hk
    simp
  | insert a S ha ih =>
    intro k hk
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ i ∈ S, (Polynomial.X + Polynomial.C (d i))
    have hmul : ((Polynomial.X + Polynomial.C (d a)) * P).coeff (S.card + 1 - k) =
        (Polynomial.X * P).coeff (S.card + 1 - k) +
          d a * P.coeff (S.card + 1 - k) := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [hmul]
    cases k with
    | zero =>
      have hdeg : P.natDegree < S.card + 1 :=
        lt_of_le_of_lt (prod_X_add_C_natDegree_le S d) (Nat.lt_succ_self _)
      rw [Nat.sub_zero, Polynomial.coeff_X_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg,
        mul_zero, add_zero]
      have h0 := ih 0 (Nat.zero_le _)
      simpa using h0
    | succ k' =>
      have hsub : S.card + 1 - (k' + 1) = S.card - k' := by omega
      rw [hsub]
      have hk'_le : k' ≤ S.card := by
        rw [Finset.card_insert_of_notMem ha] at hk; omega
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · have himg : ∑ T ∈ (S.powersetCard k').image (insert a), ∏ i ∈ T, d i =
            d a * ∑ T ∈ S.powersetCard k', ∏ i ∈ T, d i := by
          rw [Finset.sum_image]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT => ?_
            have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
            exact Finset.prod_insert haT
          · intro T₁ hT₁ T₂ hT₂ heq
            have ha₁ : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
            have ha₂ : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
            have := congrArg (fun U => U.erase a) heq
            simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
        rw [himg, ← ih k' hk'_le]
        congr 1
        by_cases hlt : k' < S.card
        · have hsucc : S.card - k' = (S.card - (k' + 1)) + 1 := by omega
          rw [hsucc, Polynomial.coeff_X_mul]
          exact ih (k' + 1) (by omega)
        · have heq : k' = S.card := by omega
          subst heq
          rw [Nat.sub_self, Polynomial.coeff_X_mul_zero]
          symm
          refine Finset.sum_eq_zero fun T hT => ?_
          exfalso
          have h1 := (Finset.mem_powersetCard.mp hT).1
          have h2 := (Finset.mem_powersetCard.mp hT).2
          have hle := Finset.card_le_card h1
          omega
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_image] at hT2
        rcases hT2 with ⟨U, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a U))

private lemma elemSymm_pad_zero {K : Type*} [Field K] {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    let d : Fin n → TruncPoly K m := fun i =>
      if h : i.val < m then truncMk K m (MvPolynomial.X ⟨i.val, h⟩) else 0
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ T, d i) =
      elemSymmTrunc K m k := by
  intro d
  have hsum_filt :
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ T, d i =
      ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun T => ∀ i ∈ T, i.val < m),
        ∏ i ∈ T, d i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : ∀ i ∈ T, i.val < m
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      push Not at h
      rcases h with ⟨i, hiT, him⟩
      refine Finset.prod_eq_zero hiT ?_
      simp only [d, dite_eq_right (not_lt.mpr him)]
  rw [hsum_filt]
  simp only [elemSymmTrunc, elemSymmPoly, map_sum, map_prod]
  refine Finset.sum_bij (fun T hT =>
      (Finset.univ : Finset (Fin m)).filter (fun j => Fin.castLE hmn j ∈ T)) ?_ ?_ ?_ ?_
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTk, hTlt⟩
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hTk).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hTcard]
    refine Finset.card_bij (fun j _ => Fin.castLE hmn j) ?_ ?_ ?_
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro a _ b _ hab; exact Fin.castLE_injective hmn hab
    · intro i hi
      refine ⟨⟨i.val, hTlt i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := (Finset.mem_filter.mp hT₁).2
    have h2 := (Finset.mem_filter.mp hT₂).2
    ext i
    constructor
    · intro hi
      have hmem : (⟨i.val, h1 i hi⟩ : Fin m) ∈
          (Finset.univ : Finset (Fin m)).filter (fun j => Fin.castLE hmn j ∈ T₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro hi
      have hmem : (⟨i.val, h2 i hi⟩ : Fin m) ∈
          (Finset.univ : Finset (Fin m)).filter (fun j => Fin.castLE hmn j ∈ T₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
  · intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    refine ⟨S.image (Fin.castLE hmn), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hmn), hScard]
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
        exact j.isLt
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, hab⟩
        have : a = j := Fin.castLE_injective hmn hab
        rwa [← this]
      · intro hj; exact ⟨j, hj, rfl⟩
  · intro T hT
    have hTlt := (Finset.mem_filter.mp hT).2
    refine Finset.prod_bij (fun i hi => (⟨i.val, hTlt i hi⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro a _ b _ hab
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hab)
    · intro j hj
      exact ⟨Fin.castLE hmn j, (Finset.mem_filter.mp hj).2, rfl⟩
    · intro i hi
      simp only [d, dite_eq_left (hTlt i hi)]

/-- Generic `n × n` matrix over `K[X_{i,j}]`. -/
noncomputable def glGenMatrix (K : Type*) [CommSemiring K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The matrix equation relations `X² = 0` for `GL_n` in `K[X_{i,j}]`. -/
def glSquareZeroRel (K : Type*) [Field K] (n : ℕ) :
    Set (MvPolynomial (Fin n × Fin n) K) :=
  {p | ∃ i j : Fin n, p = ((glGenMatrix K n) ^ 2) i j}

/-- The `k`-th characteristic polynomial coefficient `C_k` of the generic `n × n` matrix. -/
noncomputable def glCharCoeff (K : Type*) [Field K] (n k : ℕ) :
    MvPolynomial (Fin n × Fin n) K :=
  (glGenMatrix K n).charpoly.coeff (n - k)

private lemma truncMk_X_sq_eq_zero {K : Type*} [Field K] {m : ℕ} (i : Fin m) :
    (truncMk K m (MvPolynomial.X i)) ^ 2 = 0 := by
  rw [← map_pow, truncMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- `GL_n` minimal scalar relation independence (`cor:minimal`):
for `s = 2^r` and `2s ≤ n + 1`, the `s`-th characteristic polynomial coefficient `C_s` is NOT in
the ideal generated by the matrix entries of `X² = 0` and all lower coefficients `{C_j | 0 < j < s}`. -/
theorem gl_n_minimal_scalar_independent {K : Type*} [Field K] [CharP K 2]
    (n r : ℕ) (hbound : 2 * 2 ^ r ≤ n + 1) :
    glCharCoeff K n (2 ^ r) ∉
      Ideal.span (glSquareZeroRel K n ∪
        {x : MvPolynomial (Fin n × Fin n) K |
          ∃ j, 0 < j ∧ j < 2 ^ r ∧ x = glCharCoeff K n j}) := by
  set s := 2 ^ r
  set m := 2 * s - 1
  have hs_pos : 1 ≤ s := Nat.one_le_two_pow
  have hmn : m ≤ n := by omega
  let d : Fin n → TruncPoly K m := fun i =>
    if h : i.val < m then truncMk K m (MvPolynomial.X ⟨i.val, h⟩) else 0
  let ev : MvPolynomial (Fin n × Fin n) K →ₐ[K] TruncPoly K m :=
    MvPolynomial.aeval fun p => if p.1 = p.2 then d p.1 else 0
  have hev_mat : (glGenMatrix K n).map ev = Matrix.diagonal d := by
    ext i j
    simp only [glGenMatrix, Matrix.map_apply, Matrix.of_apply, ev, MvPolynomial.aeval_X,
      Matrix.diagonal_apply]
  have hd_sq : ∀ i : Fin n, (d i) ^ 2 = 0 := by
    intro i
    simp only [d]
    split_ifs with h
    · exact truncMk_X_sq_eq_zero ⟨i.val, h⟩
    · simp
  have hev_sq : ∀ i j : Fin n, ev (((glGenMatrix K n) ^ 2) i j) = 0 := by
    intro i j
    have hmap : ((glGenMatrix K n) ^ 2).map ev = (Matrix.diagonal d) ^ 2 := by
      rw [sq, sq, Matrix.map_mul, hev_mat]
    have hij := congrFun (congrFun hmap i) j
    rw [Matrix.map_apply] at hij
    rw [hij, sq, Matrix.diagonal_mul_diagonal]
    have hdiag0 : (fun k => d k * d k) = (fun _ => (0 : TruncPoly K m)) := by
      funext k
      rw [← sq, hd_sq k]
    rw [hdiag0, Matrix.diagonal_zero, Matrix.zero_apply]
  have hev_char : ∀ k ≤ n, ev (glCharCoeff K n k) = elemSymmTrunc K m k := by
    intro k hk
    unfold glCharCoeff
    have h1 := congrArg (fun P => P.coeff (n - k))
      (Matrix.charpoly_map (glGenMatrix K n) ev.toRingHom)
    rw [Polynomial.coeff_map] at h1
    change ev.toRingHom ((glGenMatrix K n).charpoly.coeff (n - k)) = elemSymmTrunc K m k
    rw [← h1]
    have hev_eq : (glGenMatrix K n).map (ev.toRingHom : _ → _) = Matrix.diagonal d := hev_mat
    rw [hev_eq]
    have hcp : (Matrix.diagonal d).charpoly = ∏ i : Fin n, (Polynomial.X + Polynomial.C (d i)) := by
      unfold Matrix.charpoly Matrix.charmatrix
      have hdm : Matrix.scalar (Fin n) Polynomial.X -
            Polynomial.C.mapMatrix (Matrix.diagonal d) =
          Matrix.diagonal (fun i => Polynomial.X + Polynomial.C (d i)) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, sub_eq_add_neg, ← map_neg,
            neg_eq_self_of_char2_alg (K := K) (d i)]
        · simp [hij]
      rw [hdm, Matrix.det_diagonal]
    rw [hcp]
    have hcoeff := prod_X_add_C_coeff (Finset.univ : Finset (Fin n)) d k (by simpa using hk)
    simp only [Finset.card_univ, Fintype.card_fin] at hcoeff
    rw [hcoeff]
    exact elemSymm_pad_zero hmn k
  intro hmem
  have himg : ev (glCharCoeff K n s) ∈
      Ideal.span {x : TruncPoly K m | ∃ j, 0 < j ∧ j < s ∧ x = elemSymmTrunc K m j} := by
    have hmap_mem : ev (glCharCoeff K n s) ∈
        Ideal.map ev.toRingHom
          (Ideal.span (glSquareZeroRel K n ∪
            {x | ∃ j, 0 < j ∧ j < s ∧ x = glCharCoeff K n j})) :=
      Ideal.mem_map_of_mem ev.toRingHom hmem
    rw [Ideal.map_span] at hmap_mem
    have hle : Ideal.span (ev.toRingHom '' (glSquareZeroRel K n ∪
          {x | ∃ j, 0 < j ∧ j < s ∧ x = glCharCoeff K n j})) ≤
        Ideal.span {x : TruncPoly K m | ∃ j, 0 < j ∧ j < s ∧ x = elemSymmTrunc K m j} := by
      rw [Ideal.span_le]
      rintro y ⟨p, hp, rfl⟩
      rcases hp with ⟨i, j, rfl⟩ | ⟨j, hj0, hjs, rfl⟩
      · change ev (((glGenMatrix K n) ^ 2) i j) ∈ _
        rw [hev_sq i j]
        exact Ideal.zero_mem _
      · change ev (glCharCoeff K n j) ∈ _
        rw [hev_char j (by omega)]
        exact Ideal.subset_span ⟨j, hj0, hjs, rfl⟩
    exact hle hmap_mem
  rw [hev_char s (by omega)] at himg
  exact minimal_power_of_two_necessity r himg

/-! ##### Symplectic `Sp_{2n}` Pfaffian presentation and independence corollary -/

/-- Variables for the symplectic presentation `\eqref{eq:sp}`: a vector `v ∈ R^{2n}` and the
upper-triangular entries `p_{ij}` (`i < j`) of an alternating `2n × 2n` matrix `p`. -/
inductive SpVar (n : ℕ) : Type
  | vec (i : Fin (2 * n)) : SpVar n
  | mat (i j : Fin (2 * n)) (h : i < j) : SpVar n
  deriving DecidableEq

/-- Block-diagonal alternating `2n × 2n` matrix with `2 × 2` blocks `d_k * [[0, 1], [1, 0]]`. -/
def blockAlt {R : Type*} [Zero R] {n : ℕ} (d : Fin n → R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 ∧ i ≠ j then d ⟨i.val / 2, by omega⟩ else 0

/-- Standard symplectic form matrix `J = diag(J_2, …, J_2)` on `Fin (2 * n)`. -/
def sympJ (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  blockAlt (fun _ : Fin n => (1 : R))

/-- Generic alternating `2n × 2n` matrix `p` (in char 2, symmetric with zero diagonal) over
`MvPolynomial (SpVar n) K`. -/
noncomputable def spGenP (K : Type*) [CommSemiring K] (n : ℕ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (SpVar n) K) :=
  Matrix.of fun i j =>
    if h : i < j then MvPolynomial.X (SpVar.mat i j h)
    else if h' : j < i then MvPolynomial.X (SpVar.mat j i h')
    else 0

/-- Generic vector `v` of length `2n` over `MvPolynomial (SpVar n) K`. -/
noncomputable def spGenV (K : Type*) [CommSemiring K] (n : ℕ) :
    Fin (2 * n) → MvPolynomial (SpVar n) K :=
  fun i => MvPolynomial.X (SpVar.vec i)

/-- Characteristic-2 Pfaffian of a `2n × 2n` matrix via recursive Laplace expansion along row 0
(`(-1)^(j-1) = 1` in char 2). -/
def pfaffian {R : Type*} [Semiring R] :
    ∀ {n : ℕ}, Matrix (Fin (2 * n)) (Fin (2 * n)) R → R
  | 0, _ => 1
  | n + 1, A =>
      ∑ j : Fin (2 * n + 1),
        A 0 j.succ *
          pfaffian (A.submatrix (fun k : Fin (2 * n) => (j.succAbove k).succ)
            (fun k : Fin (2 * n) => (j.succAbove k).succ))

private lemma pfaffian_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) : ∀ {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
    f (pfaffian A) = pfaffian (A.map f)
  | 0, _ => by simp [pfaffian]
  | n + 1, A => by
    simp only [pfaffian, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pfaffian_map f]
    rfl

private lemma pfaffian_blockAlt {R : Type*} [CommSemiring R] :
    ∀ {n : ℕ} (d : Fin n → R), pfaffian (blockAlt d) = ∏ k : Fin n, d k
  | 0, _ => by simp [pfaffian]
  | n + 1, d => by
    rw [pfaffian, Fin.prod_univ_succ]
    rw [Finset.sum_eq_single (0 : Fin (2 * n + 1))]
    · have h01 : blockAlt d (0 : Fin (2 * (n + 1))) (0 : Fin (2 * n + 1)).succ = d 0 := by
        simp only [blockAlt, Matrix.of_apply]
        have hcond : (0 : Fin (2 * (n + 1))).val / 2 =
            ((0 : Fin (2 * n + 1)).succ : Fin (2 * (n + 1))).val / 2 ∧
            (0 : Fin (2 * (n + 1))) ≠ (0 : Fin (2 * n + 1)).succ := by
          refine ⟨by simp, by intro h; simp at h⟩
        rw [ite_eq_left hcond]
        congr 1
        exact Fin.ext (by simp)
      have hsub : (blockAlt d).submatrix
            (fun k : Fin (2 * n) => ((0 : Fin (2 * n + 1)).succAbove k).succ)
            (fun k : Fin (2 * n) => ((0 : Fin (2 * n + 1)).succAbove k).succ) =
          blockAlt (fun k : Fin n => d k.succ) := by
        ext a b
        simp only [Matrix.submatrix_apply, blockAlt, Matrix.of_apply, Fin.succAbove_zero]
        have hdiv : a.succ.succ.val / 2 = b.succ.succ.val / 2 ↔ a.val / 2 = b.val / 2 := by
          simp only [Fin.val_succ]; omega
        have hne : a.succ.succ ≠ b.succ.succ ↔ a ≠ b := by
          simp [Fin.ext_iff]
        by_cases h : a.val / 2 = b.val / 2 ∧ a ≠ b
        · rw [ite_eq_left ⟨hdiv.mpr h.1, hne.mpr h.2⟩, ite_eq_left h]
          congr 1
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        · rw [ite_eq_right (by tauto), ite_eq_right h]
      rw [h01, hsub, pfaffian_blockAlt]
    · intro j _ hj0
      have h0j : blockAlt d (0 : Fin (2 * (n + 1))) j.succ = 0 := by
        simp only [blockAlt, Matrix.of_apply]
        rw [ite_eq_right]
        rintro ⟨hdiv, _⟩
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        simp only [Fin.val_zero, Fin.val_succ] at hdiv
        omega
      rw [h0j, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma blockAlt_mul_sympJ_mul_blockAlt_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (d : Fin n → R) (hd : ∀ k : Fin n, (d k) ^ 2 = 0) :
    blockAlt d * sympJ R n * blockAlt d = 0 := by
  have hpartner : ∀ i : Fin (2 * n), ∃ j : Fin (2 * n),
      (i.val / 2 = j.val / 2 ∧ i ≠ j) ∧
      ∀ k : Fin (2 * n), (i.val / 2 = k.val / 2 ∧ i ≠ k) → k = j := by
    intro i
    by_cases hev : i.val % 2 = 0
    · refine ⟨⟨i.val + 1, by omega⟩, ⟨by simp; omega, by intro h; simp [Fin.ext_iff] at h⟩, ?_⟩
      intro k ⟨hkdiv, hkne⟩
      apply Fin.ext
      have : k.val ≠ i.val := fun h => hkne (Fin.ext h.symm)
      dsimp; omega
    · refine ⟨⟨i.val - 1, by omega⟩, ⟨by simp; omega, by intro h; simp [Fin.ext_iff] at h; omega⟩, ?_⟩
      intro k ⟨hkdiv, hkne⟩
      apply Fin.ext
      have : k.val ≠ i.val := fun h => hkne (Fin.ext h.symm)
      dsimp; omega
  have hmul : blockAlt d * sympJ R n = Matrix.diagonal (fun i : Fin (2 * n) => d ⟨i.val / 2, by omega⟩) := by
    ext i k
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    obtain ⟨j, ⟨hjdiv, hjne⟩, hjuniq⟩ := hpartner i
    rw [Finset.sum_eq_single j]
    · have h1 : blockAlt d i j = d ⟨i.val / 2, by omega⟩ := by
        simp only [blockAlt, Matrix.of_apply]
        exact ite_eq_left ⟨hjdiv, hjne⟩
      rw [h1]
      by_cases hik : i = k
      · subst hik
        have h2 : sympJ R n j i = 1 := by
          simp only [sympJ, blockAlt, Matrix.of_apply]
          exact ite_eq_left ⟨hjdiv.symm, hjne.symm⟩
        rw [h2, ite_eq_left rfl, mul_one]
      · have h2 : sympJ R n j k = 0 := by
          simp only [sympJ, blockAlt, Matrix.of_apply]
          rw [ite_eq_right]
          rintro ⟨hjkdiv, hjkne⟩
          have h1' : i.val / 2 = k.val / 2 := hjdiv.trans hjkdiv
          have hk_eq_j : k = j := hjuniq k ⟨h1', hik⟩
          exact hjkne hk_eq_j.symm
        rw [h2, ite_eq_right hik, mul_zero]
    · intro l _ hlj
      have hnot : ¬(i.val / 2 = l.val / 2 ∧ i ≠ l) := fun h => hlj (hjuniq l h)
      simp only [blockAlt, Matrix.of_apply, ite_eq_right hnot, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [hmul]
  ext i j
  simp only [Matrix.diagonal_mul, blockAlt, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with h
  · rw [← sq, hd]
  · rw [mul_zero]

/-- The Pfaffian polynomial `Pf(t J + p)` in `Polynomial R`. -/
noncomputable def spPfaffPoly {R : Type*} [CommRing R] (n : ℕ)
    (p : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : Polynomial R :=
  pfaffian ((Polynomial.X : Polynomial R) • sympJ (Polynomial R) n + p.map Polynomial.C)

/-- Matrix-equation relations `p J v = 0` and `p J p = 0` for `Sp_{2n}`. -/
def spMatrixRel (K : Type*) [Field K] (n : ℕ) :
    Set (MvPolynomial (SpVar n) K) :=
  {q | ∃ i : Fin (2 * n),
      q = (spGenP K n * sympJ (MvPolynomial (SpVar n) K) n).mulVec (spGenV K n) i} ∪
  {q | ∃ i j : Fin (2 * n),
      q = (spGenP K n * sympJ (MvPolynomial (SpVar n) K) n * spGenP K n) i j}

/-- The `k`-th scalar Pfaffian coefficient `C_k` of `Pf(t J + p)` for `Sp_{2n}`. -/
noncomputable def spPfaffCoeff (K : Type*) [Field K] (n k : ℕ) :
    MvPolynomial (SpVar n) K :=
  (spPfaffPoly n (spGenP K n)).coeff (n - k)

/-- `Sp_{2n}` minimal scalar relation independence (`cor:minimal`):
for `s = 2^r` and `2s ≤ n + 1`, the scalar Pfaffian relation `C_s` is NOT in the ideal
generated by the matrix equations `p J v = 0`, `p J p = 0`, and all lower `{C_j | 0 < j < s}`. -/
theorem sp_2n_minimal_scalar_independent {K : Type*} [Field K] [CharP K 2]
    (n r : ℕ) (hbound : 2 * 2 ^ r ≤ n + 1) :
    spPfaffCoeff K n (2 ^ r) ∉
      Ideal.span (spMatrixRel K n ∪
        {x : MvPolynomial (SpVar n) K |
          ∃ j, 0 < j ∧ j < 2 ^ r ∧ x = spPfaffCoeff K n j}) := by
  set s := 2 ^ r
  set m := 2 * s - 1
  have hs_pos : 1 ≤ s := Nat.one_le_two_pow
  have hmn : m ≤ n := by omega
  let d : Fin n → TruncPoly K m := fun k =>
    if h : k.val < m then truncMk K m (MvPolynomial.X ⟨k.val, h⟩) else 0
  let ev : MvPolynomial (SpVar n) K →ₐ[K] TruncPoly K m :=
    MvPolynomial.aeval fun
      | SpVar.vec _ => 0
      | SpVar.mat i j _ => blockAlt d i j
  have hd_sq : ∀ k : Fin n, (d k) ^ 2 = 0 := by
    intro k
    simp only [d]
    split_ifs with h
    · exact truncMk_X_sq_eq_zero ⟨k.val, h⟩
    · simp
  have hev_p : (spGenP K n).map ev = blockAlt d := by
    ext i j
    simp only [spGenP, Matrix.map_apply, Matrix.of_apply]
    by_cases hlt : i < j
    · simp [hlt, ev]
    · by_cases hgt : j < i
      · simp only [dite_eq_right hlt, dite_eq_left hgt, ev, MvPolynomial.aeval_X,
          blockAlt, Matrix.of_apply]
        by_cases hdiv : j.val / 2 = i.val / 2 ∧ j ≠ i
        · rw [ite_eq_left hdiv, ite_eq_left ⟨hdiv.1.symm, hdiv.2.symm⟩]
          congr 1; exact Fin.ext hdiv.1
        · rw [ite_eq_right hdiv, ite_eq_right]
          rintro ⟨h1, h2⟩
          exact hdiv ⟨h1.symm, h2.symm⟩
      · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst hij
        simp [blockAlt]
  have hev_J : (sympJ (MvPolynomial (SpVar n) K) n).map ev = sympJ (TruncPoly K m) n := by
    ext i j
    simp only [sympJ, blockAlt, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hev_v : (fun i => ev (spGenV K n i)) = 0 := by
    funext i
    simp [spGenV, ev]
  have hev_pJv : ∀ i : Fin (2 * n),
      ev ((spGenP K n * sympJ (MvPolynomial (SpVar n) K) n).mulVec (spGenV K n) i) = 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hvk : ev (spGenV K n k) = 0 := congrFun hev_v k
    rw [hvk, mul_zero]
  have hev_pJp : ∀ i j : Fin (2 * n),
      ev ((spGenP K n * sympJ (MvPolynomial (SpVar n) K) n * spGenP K n) i j) = 0 := by
    intro i j
    have hmap : (spGenP K n * sympJ (MvPolynomial (SpVar n) K) n * spGenP K n).map ev =
        blockAlt d * sympJ (TruncPoly K m) n * blockAlt d := by
      rw [Matrix.map_mul, Matrix.map_mul, hev_p, hev_J]
    have hij := congrFun (congrFun hmap i) j
    rw [Matrix.map_apply] at hij
    rw [hij, blockAlt_mul_sympJ_mul_blockAlt_eq_zero d hd_sq, Matrix.zero_apply]
  have hev_pfaff : ∀ k ≤ n, ev (spPfaffCoeff K n k) = elemSymmTrunc K m k := by
    intro k hk
    unfold spPfaffCoeff
    have hpoly : Polynomial.map ev.toRingHom (spPfaffPoly n (spGenP K n)) =
        spPfaffPoly n (blockAlt d) := by
      unfold spPfaffPoly
      change (Polynomial.mapRingHom ev.toRingHom) (pfaffian _) = pfaffian _
      rw [pfaffian_map (Polynomial.mapRingHom ev.toRingHom)]
      congr 1
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C]
      have hJij : Polynomial.map ev.toRingHom
          (sympJ (Polynomial (MvPolynomial (SpVar n) K)) n i j) =
          sympJ (Polynomial (TruncPoly K m)) n i j := by
        simp only [sympJ, blockAlt, Matrix.of_apply]
        split_ifs <;> simp
      have hpij : ev.toRingHom (spGenP K n i j) = blockAlt d i j := by
        have := congrFun (congrFun hev_p i) j
        simpa [Matrix.map_apply] using this
      rw [hJij, hpij]
    have hcoeff_eq := congrArg (fun P => P.coeff (n - k)) hpoly
    rw [Polynomial.coeff_map] at hcoeff_eq
    change ev.toRingHom ((spPfaffPoly n (spGenP K n)).coeff (n - k)) = elemSymmTrunc K m k
    rw [hcoeff_eq]
    have hblock : spPfaffPoly n (blockAlt d) = ∏ i : Fin n, (Polynomial.X + Polynomial.C (d i)) := by
      unfold spPfaffPoly
      have hmat : (Polynomial.X : Polynomial (TruncPoly K m)) •
            sympJ (Polynomial (TruncPoly K m)) n +
            (blockAlt d).map Polynomial.C =
          blockAlt (fun i : Fin n => Polynomial.X + Polynomial.C (d i)) := by
        apply Matrix.ext
        intro i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sympJ, blockAlt,
          Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp
      rw [hmat, pfaffian_blockAlt]
    rw [hblock]
    have hcoeff := prod_X_add_C_coeff (Finset.univ : Finset (Fin n)) d k (by simpa using hk)
    simp only [Finset.card_univ, Fintype.card_fin] at hcoeff
    rw [hcoeff]
    exact elemSymm_pad_zero hmn k
  intro hmem
  have himg : ev (spPfaffCoeff K n s) ∈
      Ideal.span {x : TruncPoly K m | ∃ j, 0 < j ∧ j < s ∧ x = elemSymmTrunc K m j} := by
    have hmap_mem : ev (spPfaffCoeff K n s) ∈
        Ideal.map ev.toRingHom
          (Ideal.span (spMatrixRel K n ∪
            {x | ∃ j, 0 < j ∧ j < s ∧ x = spPfaffCoeff K n j})) :=
      Ideal.mem_map_of_mem ev.toRingHom hmem
    rw [Ideal.map_span] at hmap_mem
    have hle : Ideal.span (ev.toRingHom '' (spMatrixRel K n ∪
          {x | ∃ j, 0 < j ∧ j < s ∧ x = spPfaffCoeff K n j})) ≤
        Ideal.span {x : TruncPoly K m | ∃ j, 0 < j ∧ j < s ∧ x = elemSymmTrunc K m j} := by
      rw [Ideal.span_le]
      rintro y ⟨p, hp, rfl⟩
      rcases hp with (⟨i, rfl⟩ | ⟨i, j, rfl⟩) | ⟨j, hj0, hjs, rfl⟩
      · change ev ((spGenP K n * sympJ (MvPolynomial (SpVar n) K) n).mulVec (spGenV K n) i) ∈ _
        rw [hev_pJv i]
        exact Ideal.zero_mem _
      · change ev ((spGenP K n * sympJ (MvPolynomial (SpVar n) K) n * spGenP K n) i j) ∈ _
        rw [hev_pJp i j]
        exact Ideal.zero_mem _
      · change ev (spPfaffCoeff K n j) ∈ _
        rw [hev_pfaff j (by omega)]
        exact Ideal.subset_span ⟨j, hj0, hjs, rfl⟩
    exact hle hmap_mem
  rw [hev_pfaff s (by omega)] at himg
  exact minimal_power_of_two_necessity r himg

end CorMinimal

/-!
## Section 3: `eq:middle` — Middle-Minor Product Identity for `SL_{2s}`
-/

section EqMiddle

/-- Cardinality of the complement of an `s`-subset of `Fin (2 * s)` is `s`. -/
lemma card_compl_eq_s {s : ℕ} {I : Finset (Fin (2 * s))} (hI : I.card = s) :
    Iᶜ.card = s := by
  rw [Finset.card_compl, Fintype.card_fin]
  omega

/-- The `s × s` minor `det Z_{I, J}` of a `2s × 2s` matrix `Z`. -/
def subDet {R : Type*} [CommRing R] {s : ℕ}
    (Z : Matrix (Fin (2 * s)) (Fin (2 * s)) R)
    (I J : Finset (Fin (2 * s))) (hI : I.card = s) (hJ : J.card = s) : R :=
  Matrix.det (Z.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ))

private lemma intUnits_cast_eq_one_char2 {K : Type*} [Field K] [CharP K 2] (u : ℤˣ) :
    ((u : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [CharTwo.neg_eq]

private lemma det_submatrix_equiv_char2 {K : Type*} [Field K] [CharP K 2]
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix α α K) (e₁ e₂ : β ≃ α) :
    (M.submatrix e₁ e₂).det = M.det := by
  let σ : Equiv.Perm α := e₁.symm.trans e₂
  have hmat : M.submatrix e₁ e₂ = (M.submatrix id σ).submatrix e₁ e₁ := by
    ext x y
    simp [σ]
  rw [hmat, Matrix.det_submatrix_equiv_self]
  have htr : (M.submatrix id σ)ᵀ = Mᵀ.submatrix σ id := rfl
  rw [← Matrix.det_transpose, htr, Matrix.det_permute, Matrix.det_transpose,
    intUnits_cast_eq_one_char2, one_mul]

private lemma exists_det_submatrix_ne_zero_of_rank {K : Type*} [Field K] {s : ℕ}
    (A : Matrix (Fin (2 * s)) (Fin s) K) (hA : A.rank = s) :
    ∃ (I₀ : Finset (Fin (2 * s))) (hI₀ : I₀.card = s),
      (A.submatrix (I₀.orderEmbOfFin hI₀) id).det ≠ 0 := by
  have htr_rank : Aᵀ.rank = s := by rw [Matrix.rank_transpose, hA]
  have hrange_top : LinearMap.range Aᵀ.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, htr_rank, Module.finrank_fin_fun]
  have hspan_rows : Submodule.span K (Set.range fun i : Fin (2 * s) => A i) = ⊤ := by
    rw [eq_top_iff, ← hrange_top]
    rintro _ ⟨v, rfl⟩
    have hmul : Aᵀ.mulVecLin v = ∑ i : Fin (2 * s), v i • A i := by
      ext j
      simp [Matrix.vecMul, dotProduct, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨b, hb_sub, hb_span, hb_indep⟩ :=
    exists_linearIndependent K (Set.range fun i : Fin (2 * s) => A i)
  rw [hspan_rows] at hb_span
  have hb_fin : b.Finite := (Set.finite_range _).subset hb_sub
  let bf : Finset (Fin s → K) := hb_fin.toFinset
  have hpick : ∀ v : bf, ∃ i : Fin (2 * s), A i = v.1 := fun v =>
    hb_sub (hb_fin.mem_toFinset.mp v.2)
  choose idx hidx using hpick
  let I₀ : Finset (Fin (2 * s)) := Finset.univ.image idx
  have hidx_inj : Function.Injective idx := by
    intro v₁ v₂ heq
    apply Subtype.ext
    rw [← hidx v₁, ← hidx v₂, heq]
  have hI₀_card : I₀.card = bf.card := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_coe]
  let bBasis : Module.Basis b K (Fin s → K) :=
    Module.Basis.mk hb_indep (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span])
  let _ : Fintype b := hb_fin.fintype
  have hcard_b : Fintype.card b = s := by
    have := Module.finrank_eq_card_basis bBasis
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  have hbf_card : bf.card = s := by
    calc
      bf.card = Fintype.card b := by
        simp [bf]
      _ = s := hcard_b
  have hI₀ : I₀.card = s := hI₀_card.trans hbf_card
  refine ⟨I₀, hI₀, ?_⟩
  set eI₀ := I₀.orderEmbOfFin hI₀
  have hrows_indep : LinearIndependent K (fun k : Fin s => A (eI₀ k)) := by
    have hbij : ∀ k : Fin s, ∃ v : bf, eI₀ k = idx v := by
      intro k
      have hmem : eI₀ k ∈ I₀ := Finset.orderEmbOfFin_mem I₀ hI₀ k
      rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
      exact ⟨v, hv.symm⟩
    choose g hg using hbij
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ heq
      apply eI₀.injective
      rw [hg k₁, hg k₂, heq]
    have hcomp : (fun k : Fin s => A (eI₀ k)) =
        (Subtype.val : b → Fin s → K) ∘
          (fun k : Fin s => ⟨(g k).1, hb_fin.mem_toFinset.mp (g k).2⟩) := by
      funext k
      simp [hg k, hidx (g k)]
    rw [hcomp]
    refine hb_indep.comp _ ?_
    intro k₁ k₂ heq
    dsimp at heq
    exact hg_inj (Subtype.ext (Subtype.mk.inj heq))
  have hinj : Function.Injective (A.submatrix eI₀ id)ᵀ.mulVec := by
    intro v₁ v₂ hv
    have hsub : (A.submatrix eI₀ id)ᵀ.mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have hlin : ∑ k : Fin s, (v₁ - v₂) k • A (eI₀ k) = 0 := by
      ext j
      have hj := congrFun hsub j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      simpa [mul_comm] using hj
    have hall := Fintype.linearIndependent_iff.mp hrows_indep (v₁ - v₂) hlin
    funext k
    exact sub_eq_zero.mp (hall k)
  have hunit : IsUnit (A.submatrix eI₀ id)ᵀ := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet_unit : IsUnit (A.submatrix eI₀ id)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.det_transpose] at hdet_unit
  exact hdet_unit.ne_zero

/-- Characteristic-2 Grassmannian duality: if `B * A = 0` with `A : Matrix (Fin (2s)) (Fin s) K`
of rank `s` and `B : Matrix (Fin s) (Fin (2s)) K`, then there exists `c : K` such that
`det B_{Iᶜ} = c * det A_I` for EVERY `s`-subset `I ⊆ Fin (2s)`. -/
theorem grassmann_duality_char2 {K : Type*} [Field K] [CharP K 2] {s : ℕ}
    (A : Matrix (Fin (2 * s)) (Fin s) K) (B : Matrix (Fin s) (Fin (2 * s)) K)
    (hBA : B * A = 0) (hA : A.rank = s) :
    ∃ c : K, ∀ (I : Finset (Fin (2 * s))) (hI : I.card = s),
      (B.submatrix id (Iᶜ.orderEmbOfFin (card_compl_eq_s hI))).det =
        c * (A.submatrix (I.orderEmbOfFin hI) id).det := by
  obtain ⟨I₀, hI₀, hdetA₀⟩ := exists_det_submatrix_ne_zero_of_rank A hA
  set e0 := I₀.orderEmbOfFin hI₀
  set ec := I₀ᶜ.orderEmbOfFin (card_compl_eq_s hI₀)
  set A₀ : Matrix (Fin s) (Fin s) K := A.submatrix e0 id
  have hA₀_unit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hdetA₀
  set A' : Matrix (Fin (2 * s)) (Fin s) K := A * A₀⁻¹
  set B₀ : Matrix (Fin s) (Fin s) K := B.submatrix id e0
  set Bc : Matrix (Fin s) (Fin s) K := B.submatrix id ec
  set M : Matrix (Fin s) (Fin s) K := A'.submatrix ec id
  have hA'_e0 : A'.submatrix e0 id = 1 := by
    have hmul : A'.submatrix e0 id = A₀ * A₀⁻¹ := by
      ext p q; simp [A', A₀, Matrix.mul_apply]
    rw [hmul, Matrix.mul_nonsing_inv A₀ hA₀_unit]
  have hBA' : B * A' = 0 := by
    rw [← Matrix.mul_assoc, hBA, Matrix.zero_mul]
  have hB0_eq : B₀ = Bc * M := by
    ext p q
    have h0 := congrFun (congrFun hBA' p) q
    rw [Matrix.mul_apply, Matrix.zero_apply] at h0
    have hsplit : ∑ x : Fin (2 * s), B p x * A' x q =
        (∑ x ∈ I₀, B p x * A' x q) + (∑ x ∈ I₀ᶜ, B p x * A' x q) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hsum0 : ∑ x ∈ I₀, B p x * A' x q = ∑ k : Fin s, B₀ p k * (A'.submatrix e0 id) k q := by
      symm
      refine Finset.sum_bij (fun k _ => e0 k) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.orderEmbOfFin_mem I₀ hI₀ k
      · intro a _ b _ hab; exact e0.injective hab
      · intro x hx
        have hmem : x ∈ Set.range e0 := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hmem with ⟨k, rfl⟩
        exact ⟨k, Finset.mem_univ k, rfl⟩
      · intro k _; rfl
    have hsumc : ∑ x ∈ I₀ᶜ, B p x * A' x q = ∑ k : Fin s, Bc p k * M k q := by
      symm
      refine Finset.sum_bij (fun k _ => ec k) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.orderEmbOfFin_mem I₀ᶜ (card_compl_eq_s hI₀) k
      · intro a _ b _ hab; exact ec.injective hab
      · intro x hx
        have hmem : x ∈ Set.range ec := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hmem with ⟨k, rfl⟩
        exact ⟨k, Finset.mem_univ k, rfl⟩
      · intro k _; rfl
    rw [hsplit, hsum0, hA'_e0, hsumc] at h0
    have hB0_sum : ∑ k : Fin s, B₀ p k * (1 : Matrix (Fin s) (Fin s) K) k q = B₀ p q := by
      rw [← Matrix.mul_apply, Matrix.mul_one]
    rw [hB0_sum, ← Matrix.mul_apply] at h0
    have := eq_neg_of_add_eq_zero_left h0
    rwa [CharTwo.neg_eq] at this
  let eSplit : Fin s ⊕ Fin s ≃ Fin (2 * s) :=
    Equiv.ofBijective (Sum.elim e0 ec) <| by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp; omega⟩
      rintro (a | a) (b | b) hab
      · dsimp at hab; exact congrArg Sum.inl (e0.injective hab)
      · dsimp at hab
        exfalso
        have h1 : e0 a ∈ I₀ := Finset.orderEmbOfFin_mem I₀ hI₀ a
        have h2 : ec b ∈ I₀ᶜ := Finset.orderEmbOfFin_mem I₀ᶜ (card_compl_eq_s hI₀) b
        rw [hab] at h1
        exact (Finset.mem_compl.mp h2) h1
      · dsimp at hab
        exfalso
        have h1 : ec a ∈ I₀ᶜ := Finset.orderEmbOfFin_mem I₀ᶜ (card_compl_eq_s hI₀) a
        have h2 : e0 b ∈ I₀ := Finset.orderEmbOfFin_mem I₀ hI₀ b
        rw [hab] at h1
        exact (Finset.mem_compl.mp h1) h2
      · dsimp at hab; exact congrArg Sum.inr (ec.injective hab)
  have heSplit_inl : ∀ k : Fin s, eSplit (Sum.inl k) = e0 k := fun _ => rfl
  have heSplit_inr : ∀ k : Fin s, eSplit (Sum.inr k) = ec k := fun _ => rfl
  let B' : Matrix (Fin s) (Fin (2 * s)) K :=
    Matrix.of fun p x =>
      match eSplit.symm x with
      | Sum.inl k => M p k
      | Sum.inr k => (1 : Matrix (Fin s) (Fin s) K) p k
  have hB'_e0 : ∀ p k : Fin s, B' p (e0 k) = M p k := by
    intro p k
    change (match eSplit.symm (eSplit (Sum.inl k)) with
      | Sum.inl r => M p r | Sum.inr r => (1 : Matrix (Fin s) (Fin s) K) p r) = M p k
    rw [eSplit.symm_apply_apply]
  have hB'_ec : ∀ p k : Fin s, B' p (ec k) = (1 : Matrix (Fin s) (Fin s) K) p k := by
    intro p k
    change (match eSplit.symm (eSplit (Sum.inr k)) with
      | Sum.inl r => M p r | Sum.inr r => (1 : Matrix (Fin s) (Fin s) K) p r) =
      (1 : Matrix (Fin s) (Fin s) K) p k
    rw [eSplit.symm_apply_apply]
  have hB_factor : B = Bc * B' := by
    ext p x
    have hx := eSplit.apply_symm_apply x
    rcases h : eSplit.symm x with k | k
    · rw [← hx, h, heSplit_inl]
      change B₀ p k = (Bc * B') p (e0 k)
      rw [hB0_eq, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hB'_e0]
    · rw [← hx, h, heSplit_inr]
      change Bc p k = (Bc * B') p (ec k)
      rw [Matrix.mul_apply]
      have hsum : ∑ r : Fin s, Bc p r * B' r (ec k) =
          ∑ r : Fin s, Bc p r * (1 : Matrix (Fin s) (Fin s) K) r k :=
        Finset.sum_congr rfl fun r _ => by rw [hB'_ec]
      rw [hsum, ← Matrix.mul_apply, Matrix.mul_one]
  refine ⟨Bc.det * A₀.det⁻¹, fun I hI => ?_⟩
  set eI := I.orderEmbOfFin hI
  set eIc := Iᶜ.orderEmbOfFin (card_compl_eq_s hI)
  have hB_sub : (B.submatrix id eIc).det = Bc.det * (B'.submatrix id eIc).det := by
    have hmul : B.submatrix id eIc = Bc * (B'.submatrix id eIc) := by
      ext p q; rw [hB_factor]; simp [Matrix.mul_apply]
    rw [hmul, Matrix.det_mul]
  have hA_sub : (A'.submatrix eI id).det = (A.submatrix eI id).det * A₀.det⁻¹ := by
    have hmul : A'.submatrix eI id = (A.submatrix eI id) * A₀⁻¹ := by
      ext p q; simp [A', Matrix.mul_apply]
    rw [hmul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hnorm : (B'.submatrix id eIc).det = (A'.submatrix eI id).det := by
    set P : Finset (Fin s) := Finset.univ.filter (fun k => e0 k ∈ I)
    set Q : Finset (Fin s) := Finset.univ.filter (fun k => ec k ∈ I)
    have hP_card : P.card = (I ∩ I₀).card := by
      refine Finset.card_bij (fun k _ => e0 k) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hk).2, Finset.orderEmbOfFin_mem I₀ hI₀ k⟩
      · intro a _ b _ hab; exact e0.injective hab
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxI, hxI0⟩
        have hmem : x ∈ Set.range e0 := by rw [Finset.range_orderEmbOfFin]; exact hxI0
        rcases hmem with ⟨k, rfl⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI⟩, rfl⟩
    have hQ_card : Q.card = (I ∩ I₀ᶜ).card := by
      refine Finset.card_bij (fun k _ => ec k) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp hk).2, Finset.orderEmbOfFin_mem I₀ᶜ (card_compl_eq_s hI₀) k⟩
      · intro a _ b _ hab; exact ec.injective hab
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxI, hxI0c⟩
        have hmem : x ∈ Set.range ec := by rw [Finset.range_orderEmbOfFin]; exact hxI0c
        rcases hmem with ⟨k, rfl⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI⟩, rfl⟩
    have hPQ_sum : P.card + Q.card = s := by
      rw [hP_card, hQ_card, ← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ, hI]
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    have hPc_card : Pᶜ.card = Q.card := by
      have := Finset.card_compl P
      rw [Fintype.card_fin] at this
      omega
    let φ : ↥(Pᶜ) ≃ ↥Q := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hPc_card])
    let eI_equiv : Fin s ≃ ↥I :=
      Equiv.ofBijective (fun k => ⟨eI k, Finset.orderEmbOfFin_mem I hI k⟩) <| by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun a b h => eI.injective (congrArg Subtype.val h), by simp [hI]⟩
    let eIc_equiv : Fin s ≃ ↥(Iᶜ) :=
      Equiv.ofBijective (fun k => ⟨eIc k, Finset.orderEmbOfFin_mem Iᶜ (card_compl_eq_s hI) k⟩) <| by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun a b h => eIc.injective (congrArg Subtype.val h),
          by simp only [Fintype.card_fin, Fintype.card_coe, card_compl_eq_s hI]⟩
    let α_I : ↥P ⊕ ↥Q ≃ ↥I :=
      Equiv.ofBijective (fun x => match x with
        | Sum.inl p => ⟨e0 p.1, (Finset.mem_filter.mp p.2).2⟩
        | Sum.inr q => ⟨ec q.1, (Finset.mem_filter.mp q.2).2⟩) <| by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨?_, by simp [hPQ_sum, hI]⟩
          rintro (p₁ | q₁) (p₂ | q₂) heq
          · dsimp at heq
            exact congrArg Sum.inl (Subtype.ext (e0.injective (Subtype.mk.inj heq)))
          · dsimp at heq
            exfalso
            have h1 : e0 p₁.1 ∈ I₀ := Finset.orderEmbOfFin_mem I₀ hI₀ p₁.1
            have h2 : ec q₂.1 ∈ I₀ᶜ := Finset.orderEmbOfFin_mem I₀ᶜ (card_compl_eq_s hI₀) q₂.1
            rw [Subtype.mk.inj heq] at h1
            exact (Finset.mem_compl.mp h2) h1
          · dsimp at heq
            exfalso
            have h1 : ec q₁.1 ∈ I₀ᶜ := Finset.orderEmbOfFin_mem I₀ᶜ (card_compl_eq_s hI₀) q₁.1
            have h2 : e0 p₂.1 ∈ I₀ := Finset.orderEmbOfFin_mem I₀ hI₀ p₂.1
            rw [Subtype.mk.inj heq] at h1
            exact (Finset.mem_compl.mp h1) h2
          · dsimp at heq
            exact congrArg Sum.inr (Subtype.ext (ec.injective (Subtype.mk.inj heq)))
    let α : ↥P ⊕ ↥Q ≃ Fin s := α_I.trans eI_equiv.symm
    have hα_inl : ∀ p : ↥P, eI (α (Sum.inl p)) = e0 p.1 := fun p =>
      congrArg Subtype.val (eI_equiv.apply_symm_apply (α_I (Sum.inl p)))
    have hα_inr : ∀ q : ↥Q, eI (α (Sum.inr q)) = ec q.1 := fun q =>
      congrArg Subtype.val (eI_equiv.apply_symm_apply (α_I (Sum.inr q)))
    let β : ↥P ⊕ ↥Q ≃ Fin s :=
      Equiv.ofBijective (fun x => match x with
        | Sum.inl p => p.1
        | Sum.inr q => (φ.symm q).1) <| by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨?_, by simp [hPQ_sum]⟩
          rintro (p₁ | q₁) (p₂ | q₂) heq
          · dsimp at heq; exact congrArg Sum.inl (Subtype.ext heq)
          · dsimp at heq
            exfalso
            have h1 : p₁.1 ∈ P := p₁.2
            have h2 : (φ.symm q₂).1 ∈ Pᶜ := (φ.symm q₂).2
            rw [heq] at h1
            exact (Finset.mem_compl.mp h2) h1
          · dsimp at heq
            exfalso
            have h1 : (φ.symm q₁).1 ∈ Pᶜ := (φ.symm q₁).2
            have h2 : p₂.1 ∈ P := p₂.2
            rw [heq] at h1
            exact (Finset.mem_compl.mp h1) h2
          · dsimp at heq; exact congrArg Sum.inr (φ.symm.injective (Subtype.ext heq))
    let γ : ↥Q ⊕ ↥(Qᶜ) ≃ Fin s :=
      Equiv.ofBijective (fun x => match x with
        | Sum.inl q => q.1
        | Sum.inr u => u.1) <| by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨?_, ?_⟩
          · rintro (q₁ | u₁) (q₂ | u₂) heq
            · dsimp at heq; exact congrArg Sum.inl (Subtype.ext heq)
            · dsimp at heq
              exfalso
              have h1 : q₁.1 ∈ Q := q₁.2
              have h2 : u₂.1 ∈ Qᶜ := u₂.2
              rw [heq] at h1
              exact (Finset.mem_compl.mp h2) h1
            · dsimp at heq
              exfalso
              have h1 : u₁.1 ∈ Qᶜ := u₁.2
              have h2 : q₂.1 ∈ Q := q₂.2
              rw [heq] at h1
              exact (Finset.mem_compl.mp h1) h2
            · dsimp at heq; exact congrArg Sum.inr (Subtype.ext heq)
          · simp only [Fintype.card_sum, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
            have hQle : Q.card ≤ s := by omega
            omega
    let δ_Ic : ↥Q ⊕ ↥(Qᶜ) ≃ ↥(Iᶜ) :=
      Equiv.ofBijective (fun x => match x with
        | Sum.inl q => ⟨e0 (φ.symm q).1, by
            rw [Finset.mem_compl]
            intro hmem
            have hPmem : (φ.symm q).1 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            exact (Finset.mem_compl.mp (φ.symm q).2) hPmem⟩
        | Sum.inr u => ⟨ec u.1, by
            rw [Finset.mem_compl]
            intro hmem
            have hQmem : u.1 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            exact (Finset.mem_compl.mp u.2) hQmem⟩) <| by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨?_, ?_⟩
          · rintro (q₁ | u₁) (q₂ | u₂) heq
            · dsimp at heq
              exact congrArg Sum.inl (φ.symm.injective (Subtype.ext (e0.injective (Subtype.mk.inj heq))))
            · dsimp at heq
              exfalso
              have h1 : e0 (φ.symm q₁).1 ∈ I₀ := Finset.orderEmbOfFin_mem I₀ hI₀ _
              have h2 : ec u₂.1 ∈ I₀ᶜ := Finset.orderEmbOfFin_mem I₀ᶜ (card_compl_eq_s hI₀) _
              rw [Subtype.mk.inj heq] at h1
              exact (Finset.mem_compl.mp h2) h1
            · dsimp at heq
              exfalso
              have h1 : ec u₁.1 ∈ I₀ᶜ := Finset.orderEmbOfFin_mem I₀ᶜ (card_compl_eq_s hI₀) _
              have h2 : e0 (φ.symm q₂).1 ∈ I₀ := Finset.orderEmbOfFin_mem I₀ hI₀ _
              rw [Subtype.mk.inj heq] at h1
              exact (Finset.mem_compl.mp h1) h2
            · dsimp at heq
              exact congrArg Sum.inr (Subtype.ext (ec.injective (Subtype.mk.inj heq)))
          · simp only [Fintype.card_sum, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
              card_compl_eq_s hI]
            have hQle : Q.card ≤ s := by omega
            omega
    let δ : ↥Q ⊕ ↥(Qᶜ) ≃ Fin s := δ_Ic.trans eIc_equiv.symm
    have hδ_inl : ∀ q : ↥Q, eIc (δ (Sum.inl q)) = e0 (φ.symm q).1 := fun q =>
      congrArg Subtype.val (eIc_equiv.apply_symm_apply (δ_Ic (Sum.inl q)))
    have hδ_inr : ∀ u : ↥(Qᶜ), eIc (δ (Sum.inr u)) = ec u.1 := fun u =>
      congrArg Subtype.val (eIc_equiv.apply_symm_apply (δ_Ic (Sum.inr u)))
    let coreM : Matrix ↥Q ↥Q K := Matrix.of fun q q' => M q.1 (φ.symm q').1
    have hA_block : (A'.submatrix eI id).submatrix α β =
        Matrix.fromBlocks (1 : Matrix ↥P ↥P K) 0
          (Matrix.of fun q p => M q.1 p.1) coreM := by
      ext x y
      rcases x with p | q <;> rcases y with p' | q'
      · simp only [Matrix.submatrix_apply, id_eq, hα_inl, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply]
        have h1 := congrFun (congrFun hA'_e0 p.1) p'.1
        change A' (e0 p.1) p'.1 = if p = p' then 1 else 0
        by_cases hp : p = p'
        · subst hp
          simpa using h1
        · have hne : p.1 ≠ p'.1 := fun h => hp (Subtype.ext h)
          simpa [hp, hne] using h1
      · simp only [Matrix.submatrix_apply, id_eq, hα_inl, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        have h1 := congrFun (congrFun hA'_e0 p.1) (φ.symm q').1
        have hne : p.1 ≠ (φ.symm q').1 := fun h =>
          (Finset.mem_compl.mp (φ.symm q').2) (h ▸ p.2)
        change A' (e0 p.1) (φ.symm q').1 = 0
        simpa [Matrix.one_apply, hne] using h1
      · simp only [Matrix.submatrix_apply, id_eq, hα_inr, Matrix.fromBlocks_apply₂₁,
          Matrix.of_apply]
        rfl
      · simp only [Matrix.submatrix_apply, id_eq, hα_inr, Matrix.fromBlocks_apply₂₂,
          coreM, Matrix.of_apply]
        rfl
    have hB_block : (B'.submatrix id eIc).submatrix γ δ =
        Matrix.fromBlocks coreM 0
          (Matrix.of fun u q' => M u.1 (φ.symm q').1) (1 : Matrix ↥(Qᶜ) ↥(Qᶜ) K) := by
      ext x y
      rcases x with q | u <;> rcases y with q' | u'
      · simp only [Matrix.submatrix_apply, id_eq, hδ_inl, Matrix.fromBlocks_apply₁₁,
          coreM, Matrix.of_apply]
        exact hB'_e0 q.1 (φ.symm q').1
      · simp only [Matrix.submatrix_apply, id_eq, hδ_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        change B' q.1 (ec u'.1) = 0
        rw [hB'_ec, Matrix.one_apply, ite_eq_right]
        intro h
        exact (Finset.mem_compl.mp u'.2) (h ▸ q.2)
      · simp only [Matrix.submatrix_apply, id_eq, hδ_inl, Matrix.fromBlocks_apply₂₁,
          Matrix.of_apply]
        exact hB'_e0 u.1 (φ.symm q').1
      · simp only [Matrix.submatrix_apply, id_eq, hδ_inr, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply]
        change B' u.1 (ec u'.1) = if u = u' then 1 else 0
        rw [hB'_ec, Matrix.one_apply]
        by_cases hu : u = u'
        · subst hu; simp
        · have hne : u.1 ≠ u'.1 := fun h => hu (Subtype.ext h)
          simp [hu, hne]
    rw [← det_submatrix_equiv_char2 (B'.submatrix id eIc) γ δ,
      ← det_submatrix_equiv_char2 (A'.submatrix eI id) α β,
      hB_block, hA_block, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
    simp only [Matrix.det_one, one_mul, mul_one]
  rw [hB_sub, hnorm, hA_sub]
  ring

private lemma subDet_eq_zero_of_rank_lt {K : Type*} [Field K] {s : ℕ}
    {Z : Matrix (Fin (2 * s)) (Fin (2 * s)) K} (hrank : Z.rank < s)
    (I J : Finset (Fin (2 * s))) (hI : I.card = s) (hJ : J.card = s) :
    subDet Z I J hI hJ = 0 := by
  by_contra hne
  set eI := I.orderEmbOfFin hI
  set eJ := J.orderEmbOfFin hJ
  set S : Matrix (Fin s) (Fin s) K := Z.submatrix eI eJ
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hne
  have hSrank : S.rank = s := by
    have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hunit
    have hsurj : LinearMap.range S.mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro v _
      refine ⟨S⁻¹.mulVec v, ?_⟩
      change S.mulVec (S⁻¹.mulVec v) = v
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [Matrix.rank, hsurj, finrank_top, Module.finrank_fin_fun]
  let P : Matrix (Fin s) (Fin (2 * s)) K := Matrix.of fun a b => if eI a = b then 1 else 0
  let Q : Matrix (Fin (2 * s)) (Fin s) K := Matrix.of fun a b => if a = eJ b then 1 else 0
  have hS_eq : S = P * Z * Q := by
    ext a b
    have h1 : ∀ k : Fin (2 * s), (P * Z) a k = Z (eI a) k := by
      intro k
      rw [Matrix.mul_apply, Finset.sum_eq_single (eI a)]
      · simp [P]
      · intro l _ hl; simp [P, Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    change Z (eI a) (eJ b) = ∑ k : Fin (2 * s), (P * Z) a k * Q k b
    simp_rw [h1]
    rw [Finset.sum_eq_single (eJ b)]
    · simp only [Q, Matrix.of_apply, ite_true, mul_one]
    · intro l _ hl; simp only [Q, Matrix.of_apply, ite_eq_right hl, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle : S.rank ≤ Z.rank := by
    rw [hS_eq]
    exact le_trans (Matrix.rank_mul_le_left (P * Z) Q) (Matrix.rank_mul_le_right P Z)
  omega

/-- Middle-minor product identity (`eq:middle`): for every square-zero `2s × 2s` matrix `Z`
over a field of characteristic 2 and all `s`-subsets `I, J ⊆ Fin (2s)`,
`(det Z_{I, Iᶜ}) * (det Z_{J, Jᶜ}) = (det Z_{I, Jᶜ})^2`. -/
theorem sl2s_middle_minor_mul {K : Type*} [Field K] [CharP K 2] {s : ℕ}
    {Z : Matrix (Fin (2 * s)) (Fin (2 * s)) K} (hZ : Z ^ 2 = 0)
    (I J : Finset (Fin (2 * s))) (hI : I.card = s) (hJ : J.card = s) :
    subDet Z I Iᶜ hI (card_compl_eq_s hI) * subDet Z J Jᶜ hJ (card_compl_eq_s hJ) =
      (subDet Z I Jᶜ hI (card_compl_eq_s hJ)) ^ 2 := by
  by_cases hlt : Z.rank < s
  · rw [subDet_eq_zero_of_rank_lt hlt I Iᶜ hI (card_compl_eq_s hI),
      subDet_eq_zero_of_rank_lt hlt I Jᶜ hI (card_compl_eq_s hJ), zero_mul, zero_pow two_ne_zero]
  · have hge : s ≤ Z.rank := not_lt.mp hlt
    have hrange_le_ker : LinearMap.range Z.mulVecLin ≤ LinearMap.ker Z.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change Z.mulVec (Z.mulVec v) = 0
      rw [Matrix.mulVec_mulVec, ← sq, hZ, Matrix.zero_mulVec]
    have hle_ker : Z.rank ≤ Module.finrank K (LinearMap.ker Z.mulVecLin) :=
      Submodule.finrank_mono hrange_le_ker
    have hrn : Z.rank + Module.finrank K (LinearMap.ker Z.mulVecLin) = 2 * s := by
      have h := LinearMap.finrank_range_add_finrank_ker Z.mulVecLin
      rw [Module.finrank_fin_fun] at h
      exact h
    have hrank_eq : Z.rank = s := by omega
    have hfinrank_eq : Module.finrank K (LinearMap.range Z.mulVecLin) =
        Module.finrank K (LinearMap.ker Z.mulVecLin) := by
      change Z.rank = Module.finrank K (LinearMap.ker Z.mulVecLin)
      omega
    have hrange_eq_ker : LinearMap.range Z.mulVecLin = LinearMap.ker Z.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hrange_le_ker hfinrank_eq
    let b : Module.Basis (Fin s) K (LinearMap.range Z.mulVecLin) :=
      Module.finBasisOfFinrankEq K (LinearMap.range Z.mulVecLin) hrank_eq
    let A : Matrix (Fin (2 * s)) (Fin s) K := Matrix.of fun i j => (b j).1 i
    let B : Matrix (Fin s) (Fin (2 * s)) K :=
      Matrix.of fun j k => b.repr ⟨Z.mulVec (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩ j
    have hAB : A * B = Z := by
      ext i k
      rw [Matrix.mul_apply]
      have hrepr := b.sum_repr ⟨Z.mulVec (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩
      have hi := congrFun (congrArg Subtype.val hrepr) i
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hi
      have hZk : Z.mulVec (Pi.single k 1) i = Z i k := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hZk] at hi
      rw [← hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [A, B, mul_comm]
    have hA_inj : Function.Injective A.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hlin : ∑ j : Fin s, v j • b j = 0 := by
        apply Subtype.ext
        ext i
        have hi := congrFun hv i
        simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hi
      have hall := Fintype.linearIndependent_iff.mp b.linearIndependent v hlin
      exact funext hall
    have hA_rank : A.rank = s := by
      have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [LinearMap.ker_eq_bot.mpr hA_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h
      exact h
    have hZA : Z * A = 0 := by
      ext i j
      have hmem : (b j).1 ∈ LinearMap.ker Z.mulVecLin := by
        rw [← hrange_eq_ker]; exact (b j).2
      rw [LinearMap.mem_ker] at hmem
      have hi := congrFun hmem i
      simpa [A, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
    have hBA : B * A = 0 := by
      have hABA : A * (B * A) = 0 := by
        rw [← Matrix.mul_assoc, hAB, hZA]
      ext j k
      have hcol : A.mulVecLin ((B * A).mulVec (Pi.single k 1)) = 0 := by
        change A.mulVec ((B * A).mulVec (Pi.single k 1)) = 0
        rw [Matrix.mulVec_mulVec, hABA, Matrix.zero_mulVec]
      have h0 : (B * A).mulVec (Pi.single k 1) = 0 := hA_inj (by rwa [map_zero])
      have hj := congrFun h0 j
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hj
    obtain ⟨c, hc⟩ := grassmann_duality_char2 A B hBA hA_rank
    have hsub_mul : ∀ (H L : Finset (Fin (2 * s))) (hH : H.card = s) (hL : L.card = s),
        subDet Z H L hH hL =
          (A.submatrix (H.orderEmbOfFin hH) id).det *
            (B.submatrix id (L.orderEmbOfFin hL)).det := by
      intro H L hH hL
      unfold subDet
      have hm : Z.submatrix (H.orderEmbOfFin hH) (L.orderEmbOfFin hL) =
          (A.submatrix (H.orderEmbOfFin hH) id) * (B.submatrix id (L.orderEmbOfFin hL)) := by
        ext p q
        rw [← hAB]
        simp [Matrix.mul_apply]
      rw [hm, Matrix.det_mul]
    rw [hsub_mul I Iᶜ hI (card_compl_eq_s hI),
      hsub_mul J Jᶜ hJ (card_compl_eq_s hJ),
      hsub_mul I Jᶜ hI (card_compl_eq_s hJ),
      hc I hI, hc J hJ]
    ring

end EqMiddle

/-! ### Axiom Verification for Every Public Theorem -/

#print axioms minor2_ne_zero
#print axioms minor2_upper_fixed
#print axioms slAct_E21_f0
#print axioms ex_nonsplit_sl_m
#print axioms ex_nonsplit_sl_m_infinite
#print axioms slRepQuad_diag_f0
#print axioms slRepQuad_diag_minor2
#print axioms ex_nonsplit_sl_m_torus_weight
#print axioms no_equivariant_retraction_sl_m
#print axioms E21_deriv_f0_eq_minor2
#print axioms minor2Coord_ne_zero
#print axioms ex_nonsplit_lie_char2

#print axioms choose_add_pow_two_mod_two
#print axioms choose_two_mul_pow_two_sub_one_mod_two
#print axioms choose_pow_two_add_sub_one_mod_two
#print axioms lucas_binary_reduction
#print axioms cutoff_inclusion_exclusion
#print axioms cutoff_in_ideal
#print axioms minimal_scalar_relations_reduction
#print axioms sumDegS_elemSymm_eq_one
#print axioms sumDegS_mul_elemSymm_eq_zero
#print axioms minimal_power_of_two_necessity
#print axioms gl_n_minimal_scalar_independent
#print axioms sp_2n_minimal_scalar_independent

#print axioms card_compl_eq_s
#print axioms grassmann_duality_char2
#print axioms sl2s_middle_minor_mul

end CharTwo.ExtensionA204.ConcreteExamples
