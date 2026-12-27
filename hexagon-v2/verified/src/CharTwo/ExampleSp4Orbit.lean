import CharTwo.ExampleSp4Dimensions
import CharTwo.ExampleSp4Roots
import CharTwo.ExampleSp4Cocycles
import CharTwo.VertexOrbitInvariantRing

/-!
# Orbit of `(v_*, p_*)`, smooth stabilizer `J_X`, local sections, and `B' K ≃ₐ[K] R_X`

For the cascade nilpotent `X_lie = E₁₀ + E₃₂ ∈ sp₄` (`X eᵢ = fᵢ`, `X fᵢ = 0`),
with isotropic plane `L = ⟨f₁, f₂⟩`, vector `v_* = f₁ + f₂`, and bivector
`p_* = f₁ ∧ f₂`:
1. The orbit coordinates `orbV i = g_{i1} + g_{i3}` and
   `orbP i j = g_{i1} g_{j3} + g_{j1} g_{i3}` in `Coord K` satisfy `p₀₁ + p₂₃ = 0`
   and all five Plücker relations `eq:spfour`, defining `orbMap : B' K →ₐ[K] Coord K`.
2. Over every commutative `K`-algebra `R`, `FixesPair g` holds iff `g = stabMat c d e f`
   for `c, d, e, f ∈ R` (acting on `L` by `[[1 + c, c], [c, 1 + c]]`), showing the
   scheme stabilizer of `(v_*, p_*)` is smooth `≃ 𝔸⁴`. Over any char-2 field `K`,
   `stabilizer(X_lie) = Stab(v_*, p_*) = (oppFlag K).Uminus`.
3. Under the orbit map at `X_lie`, `pullOrbit (vH i) = (orbV i)^2` and
   `pullOrbit (pH i j) = (orbP i j)^2`, hence
   `pullOrbit (Untwist.val (presUntwistH b)) = (orbMap b)^2` for all `b : B' K`.
4. Explicit symplectic local sections `sec₁` over `D(s₀ s₁)` and `sec₂` over `D(s₄ s₂)`
   show `orbMap` is injective over every char-2 field `K`, and over `[IsAlgClosed K]`
   they combine with `B'_coprime_dvd` to prove `orbEquivR : B' K ≃ₐ[K] R_X`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup

variable (K : Type) [Field K] [CharP K 2]

/-! ## Orbit coordinates `orbV`, `orbP`, and `orbMap : B' K →ₐ[K] Coord K` -/

/-- The `i`-th coordinate of `g v_* = g(f₁ + f₂)` on `Sp₄`. -/
def orbV (i : Fin 4) : Coord K := entry K i 1 + entry K i 3

/-- The `(i, j)` Plücker coordinate of `g p_* = g f₁ ∧ g f₂` on `Sp₄`. -/
def orbP (i j : Fin 4) : Coord K :=
  entry K i 1 * entry K j 3 + entry K j 1 * entry K i 3

omit [CharP K 2] in
theorem orbP_symm (i j : Fin 4) : orbP K i j = orbP K j i := by
  rw [orbP, orbP, add_comm]

theorem orbP_diag (i : Fin 4) : orbP K i i = 0 := by
  rw [orbP, add_self_alg K]

omit [CharP K 2] in
theorem orbV_eval {R : Type} [CommRing R] [Algebra K R] (g : (group K).Point R) (i : Fin 4) :
    g.eval (orbV K i) = (points K R g).val i 1 + (points K R g).val i 3 := by
  rw [orbV, map_add, ← points_entry, ← points_entry]

omit [CharP K 2] in
theorem orbP_eval {R : Type} [CommRing R] [Algebra K R] (g : (group K).Point R) (i j : Fin 4) :
    g.eval (orbP K i j) =
      (points K R g).val i 1 * (points K R g).val j 3 +
      (points K R g).val j 1 * (points K R g).val i 3 := by
  rw [orbP, map_add, map_mul, map_mul, ← points_entry, ← points_entry, ← points_entry, ← points_entry]

theorem orbP_01_add_23 : orbP K 0 1 + orbP K 2 3 = 0 := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) (Coord K) => M 1 3) (generic K).prop
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
    swap, generic_entry] at h
  simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, add_zero, zero_add,
    mul_one] at h
  rw [orbP, orbP, ← h]; ring

private theorem orb_cubic (i j l : Fin 4) :
    orbV K i * orbP K j l + orbV K j * orbP K i l + orbV K l * orbP K i j = 0 := by
  unfold orbV orbP
  have h2 : (2 : Coord K) = 0 := two_eq_zero_alg K
  linear_combination
    (entry K i 1 * entry K j 1 * entry K l 3 + entry K i 1 * entry K l 1 * entry K j 3 +
     entry K j 1 * entry K l 1 * entry K i 3 + entry K i 3 * entry K j 3 * entry K l 1 +
     entry K i 3 * entry K l 3 * entry K j 1 + entry K j 3 * entry K l 3 * entry K i 1) * h2

private theorem orb_quartic :
    orbP K 0 1 * orbP K 2 3 + orbP K 0 2 * orbP K 1 3 + orbP K 0 3 * orbP K 1 2 = 0 := by
  unfold orbP
  have h2 : (2 : Coord K) = 0 := two_eq_zero_alg K
  linear_combination
    (entry K 0 1 * entry K 2 1 * entry K 1 3 * entry K 3 3 +
     entry K 0 1 * entry K 3 1 * entry K 1 3 * entry K 2 3 +
     entry K 1 1 * entry K 2 1 * entry K 0 3 * entry K 3 3 +
     entry K 1 1 * entry K 3 1 * entry K 0 3 * entry K 2 3 +
     entry K 0 1 * entry K 1 1 * entry K 2 3 * entry K 3 3 +
     entry K 2 1 * entry K 3 1 * entry K 0 3 * entry K 1 3) * h2

/-- The orbit pullback map `B' K →ₐ[K] Coord K` sending `v_i ↦ orbV i` and `p_{ij} ↦ orbP i j`. -/
def orbMap : B' K →ₐ[K] Coord K :=
  liftB' K (orbV K) (orbP K) (orbP_01_add_23 K)
    (orb_cubic K 0 1 2) (orb_cubic K 0 1 3) (orb_cubic K 0 2 3) (orb_cubic K 1 2 3) (orb_quartic K)

theorem orbMap_vB (i : Fin 4) : orbMap K (vB K i) = orbV K i :=
  liftB'_vB K _ _ _ _ _ _ _ _ i

theorem orbMap_pB (i j : Fin 4) : orbMap K (pB K i j) = orbP K i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact liftB'_pB K _ _ _ _ _ _ _ _ hlt
  · rw [pB_diag, orbP_diag, map_zero]
  · rw [pB_symm, orbP_symm]; exact liftB'_pB K _ _ _ _ _ _ _ _ hgt

/-! ## Smooth stabilizer `Stab(v_*, p_*) = stabilizer(X_lie) = (oppFlag K).Uminus` -/

/-- Base-changed `h₀` matrix in `Sp₄(R)` over any char-2 `K`-algebra `R`. -/
def h0MatAlg (R : Type) [CommRing R] [Algebra K R] : Mat R :=
  Mat.map (algebraMap K R) (h0Mat K)

theorem h0MatAlg_val {R : Type} [CommRing R] [Algebra K R] :
    (h0MatAlg K R).val = !![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1] := by
  ext i j
  change algebraMap K R ((h0Mat K).val i j) = _
  fin_cases i <;> fin_cases j <;> simp [h0Mat]

theorem h0MatAlg_sq {R : Type} [CommRing R] [Algebra K R] :
    h0MatAlg K R * h0MatAlg K R = 1 := by
  rw [h0MatAlg, ← map_mul, h0Mat_sq, map_one]

/-- Explicit 4-parameter lower-unipotent chart `𝔸⁴ → U_A⁻(R)`. -/
def lowerUniMat {R : Type} [CommRing R] [Algebra K R] (c d e f : R) : Mat R :=
  ⟨!![1, 0, 0, 0;
      d, 1, f + c * e, c;
      c, 0, 1, 0;
      f, 0, e, 1], by
    have h2 : (2 : R) = 0 := two_eq_zero_alg K
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap]
    · linear_combination d * h2 + c * f * h2
    · linear_combination f * h2 + c * e * h2
    · linear_combination c * h2
    · linear_combination f * h2 + c * e * h2
    · linear_combination e * h2
    · linear_combination c * h2⟩

theorem lowerUniMat_val {R : Type} [CommRing R] [Algebra K R] (c d e f : R) :
    (lowerUniMat K c d e f).val =
      !![1, 0, 0, 0; d, 1, f + c * e, c; c, 0, 1, 0; f, 0, e, 1] := rfl

/-- Explicit 4-parameter stabilizer chart `stabMat c d e f = h₀ * lowerUniMat c d e f * h₀`. -/
def stabMat {R : Type} [CommRing R] [Algebra K R] (c d e f : R) : Mat R :=
  h0MatAlg K R * lowerUniMat K c d e f * h0MatAlg K R

theorem stabMat_col1_col3 {R : Type} [CommRing R] [Algebra K R] (c d e f : R) :
    (stabMat K c d e f).val 0 1 = 0 ∧ (stabMat K c d e f).val 1 1 = 1 + c ∧
    (stabMat K c d e f).val 2 1 = 0 ∧ (stabMat K c d e f).val 3 1 = c ∧
    (stabMat K c d e f).val 0 3 = 0 ∧ (stabMat K c d e f).val 1 3 = c ∧
    (stabMat K c d e f).val 2 3 = 0 ∧ (stabMat K c d e f).val 3 3 = 1 + c := by
  have h2 : (2 : R) = 0 := two_eq_zero_alg K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stabMat, Mat.mul_apply, h0MatAlg_val, lowerUniMat_val]
  · simp [stabMat, Mat.mul_apply, h0MatAlg_val, lowerUniMat_val]
  · simp [stabMat, Mat.mul_apply, h0MatAlg_val, lowerUniMat_val]
  · simp only [stabMat, Mat.mul_apply, h0MatAlg_val, lowerUniMat_val]; simp; linear_combination h2
  · simp [stabMat, Mat.mul_apply, h0MatAlg_val, lowerUniMat_val]
  · simp [stabMat, Mat.mul_apply, h0MatAlg_val, lowerUniMat_val]
  · simp [stabMat, Mat.mul_apply, h0MatAlg_val, lowerUniMat_val]
  · simp only [stabMat, Mat.mul_apply, h0MatAlg_val, lowerUniMat_val]; simp [add_comm]

/-- The condition that `g ∈ Sp₄(R)` fixes `(v_*, p_*) = (f₁ + f₂, f₁ ∧ f₂)`. -/
def FixesPair {R : Type} [CommRing R] [Algebra K R] (g : Mat R) : Prop :=
  (∀ i : Fin 4, g.val i 1 + g.val i 3 = if i = 1 ∨ i = 3 then 1 else 0) ∧
  (∀ i j : Fin 4,
    g.val i 1 * g.val j 3 + g.val j 1 * g.val i 3 =
      if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0)

theorem fixesPair_iff_stabMat {R : Type} [CommRing R] [Algebra K R] (g : Mat R) :
    FixesPair K g ↔ ∃ c d e f : R, g = stabMat K c d e f := by
  have h2 : (2 : R) = 0 := two_eq_zero_alg K
  constructor
  · rintro ⟨hv, hp⟩
    have hv0 : g.val 0 1 + g.val 0 3 = 0 := by simpa using hv 0
    have hv1 : g.val 1 1 + g.val 1 3 = 1 := by simpa using hv 1
    have hv2 : g.val 2 1 + g.val 2 3 = 0 := by simpa using hv 2
    have hv3 : g.val 3 1 + g.val 3 3 = 1 := by simpa using hv 3
    have h01 : g.val 0 1 = g.val 0 3 := by linear_combination hv0 - g.val 0 3 * h2
    have h21 : g.val 2 1 = g.val 2 3 := by linear_combination hv2 - g.val 2 3 * h2
    have hg03 : g.val 0 3 = 0 := by
      have hp01 := hp 0 1; simp at hp01
      linear_combination hp01 - g.val 1 3 * hv0 - g.val 0 3 * hv1 +
        g.val 0 3 * g.val 1 3 * h2
    have hg01 : g.val 0 1 = 0 := h01.trans hg03
    have hg23 : g.val 2 3 = 0 := by
      have hp21 := hp 2 1; simp at hp21
      linear_combination hp21 - g.val 1 3 * hv2 - g.val 2 3 * hv1 +
        g.val 2 3 * g.val 1 3 * h2
    have hg21 : g.val 2 1 = 0 := h21.trans hg23
    have hc : g.val 1 3 = g.val 3 1 := by
      have hp13 := hp 1 3; simp at hp13
      linear_combination hp13 - g.val 3 3 * hv1 - g.val 1 3 * hv3 - hv3 +
        g.val 1 3 * g.val 3 3 * h2
    let c := g.val 1 3
    have hg11 : g.val 1 1 = 1 + c := by linear_combination hv1 - c * h2
    have hg31 : g.val 3 1 = c := hc.symm
    have hg33 : g.val 3 3 = 1 + c := by linear_combination hv3 - c * h2 + hc
    let h : Mat R := h0MatAlg K R * g * h0MatAlg K R
    have hcol1 : h.val 0 1 = 0 ∧ h.val 1 1 = 1 ∧ h.val 2 1 = 0 ∧ h.val 3 1 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h, Mat.mul_apply, h0MatAlg_val, hg01, hg03, hg21, hg23]
      · simp only [h, Mat.mul_apply, h0MatAlg_val]; simp [hg01, hg03, hg11, hg21, hg23, hg31, hg33, c]
        linear_combination c * h2
      · simp [h, Mat.mul_apply, h0MatAlg_val, hg21, hg23]
      · simp only [h, Mat.mul_apply, h0MatAlg_val]; simp [hg01, hg03, hg11, hg21, hg23, hg31, hg33, c]
        linear_combination (1 + 2 * g.val 1 3) * h2
    have hcol3 : h.val 0 3 = 0 ∧ h.val 1 3 = c ∧ h.val 2 3 = 0 ∧ h.val 3 3 = 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h, Mat.mul_apply, h0MatAlg_val, hg03, hg23]
      · simp [h, Mat.mul_apply, h0MatAlg_val, hg11, hg31, c]
      · simp [h, Mat.mul_apply, h0MatAlg_val, hg23]
      · simp only [h, Mat.mul_apply, h0MatAlg_val]; simp [hg11, hg33, c]
        linear_combination g.val 1 3 * h2
    have hsymp (a b : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M a b) h.prop
    have h00 : h.val 0 0 = 1 := by
      have e := hsymp 0 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        swap, hcol1.1, hcol1.2.1, hcol1.2.2.1, hcol1.2.2.2] at e
      simpa using e
    have h02 : h.val 0 2 = 0 := by
      have e := hsymp 2 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        swap, hcol1.1, hcol1.2.1, hcol1.2.2.1, hcol1.2.2.2] at e
      simpa using e
    have h20 : h.val 2 0 = c := by
      have e := hsymp 0 3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        swap, hcol3.1, hcol3.2.1, hcol3.2.2.1, hcol3.2.2.2, h00] at e
      simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, add_zero, zero_add,
        mul_one, one_mul] at e
      linear_combination e - c * h2
    have h22 : h.val 2 2 = 1 := by
      have e := hsymp 2 3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        swap, hcol3.1, hcol3.2.1, hcol3.2.2.1, hcol3.2.2.2, h02] at e
      simpa using e
    have h12 : h.val 1 2 = h.val 3 0 + c * h.val 3 2 := by
      have e := hsymp 0 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
        swap, h00, h02, h20, h22] at e
      simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, add_zero, zero_add,
        mul_one, one_mul] at e
      linear_combination e - (h.val 3 0 + c * h.val 3 2) * h2
    refine ⟨c, h.val 1 0, h.val 3 2, h.val 3 0, ?_⟩
    have hh : h = lowerUniMat K c (h.val 1 0) (h.val 3 2) (h.val 3 0) := by
      apply Mat.ext; intro i j
      rw [lowerUniMat_val]
      fin_cases i <;> fin_cases j <;>
        simp [h00, h02, h20, h22, h12, hcol1.1, hcol1.2.1, hcol1.2.2.1, hcol1.2.2.2,
          hcol3.1, hcol3.2.1, hcol3.2.2.1, hcol3.2.2.2]
    rw [stabMat, ← hh]
    calc g = (h0MatAlg K R * h0MatAlg K R) * g * (h0MatAlg K R * h0MatAlg K R) := by
            rw [h0MatAlg_sq, one_mul, mul_one]
      _ = h0MatAlg K R * h * h0MatAlg K R := by simp only [h, mul_assoc]
  · rintro ⟨c, d, e, f, rfl⟩
    obtain ⟨h01, h11, h21, h31, h03, h13, h23, h33⟩ := stabMat_col1_col3 K c d e f
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;> simp [h01, h11, h21, h31, h03, h13, h23, h33] <;> linear_combination c * h2
    · fin_cases i <;> fin_cases j <;>
        simp [h01, h11, h21, h31, h03, h13, h23, h33] <;>
        linear_combination c * (1 + c) * h2

omit [CharP K 2] in
/-- If two symplectic matrices `g₁, g` have the same `(orbV, orbP)` values, then
`g₁⁻¹ * g` fixes `(v_*, p_*)`. -/
theorem fixesPair_inv_mul {R : Type} [CommRing R] [Algebra K R] {g₁ g : Mat R}
    (hv : ∀ i : Fin 4, g₁.val i 1 + g₁.val i 3 = g.val i 1 + g.val i 3)
    (hp : ∀ i j : Fin 4,
      g₁.val i 1 * g₁.val j 3 + g₁.val j 1 * g₁.val i 3 =
        g.val i 1 * g.val j 3 + g.val j 1 * g.val i 3) :
    FixesPair K (g₁⁻¹ * g) := by
  let h := g₁⁻¹ * g
  have hmul : g₁ * h = g := mul_inv_cancel_left g₁ g
  have hvec : g₁.val.mulVec (fun k => h.val k 1 + h.val k 3) =
      g₁.val.mulVec (fun k => if k = 1 ∨ k = 3 then (1 : R) else 0) := by
    ext i
    have hi : (g₁ * h).val i 1 + (g₁ * h).val i 3 = g.val i 1 + g.val i 3 := by rw [hmul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hL : g₁.val i 0 * (h.val 0 1 + h.val 0 3) + g₁.val i 1 * (h.val 1 1 + h.val 1 3) +
        g₁.val i 2 * (h.val 2 1 + h.val 2 3) + g₁.val i 3 * (h.val 3 1 + h.val 3 3) =
        (g₁ * h).val i 1 + (g₁ * h).val i 3 := by
      rw [Mat.mul_apply g₁ h, Mat.mul_apply g₁ h]; ring
    rw [hL, hi, ← hv i]
    simp
  have hveq : (fun k : Fin 4 => h.val k 1 + h.val k 3) =
      fun k => if k = 1 ∨ k = 3 then (1 : R) else 0 := by
    have hinv := congrArg (g₁⁻¹.val.mulVec) hvec
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hinv
    have h1 : g₁⁻¹.val * g₁.val = 1 := congrArg Subtype.val (inv_mul_cancel g₁)
    rw [h1, Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    exact hinv
  let A : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of fun r s => h.val r 1 * h.val s 3 + h.val s 1 * h.val r 3
  let B : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of fun r s => if (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1) then 1 else 0
  have hmat : g₁.val * A * g₁.val.transpose = g₁.val * B * g₁.val.transpose := by
    ext i j
    have hL : (g₁.val * A * g₁.val.transpose) i j =
        (g₁ * h).val i 1 * (g₁ * h).val j 3 + (g₁ * h).val j 1 * (g₁ * h).val i 3 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, A, Matrix.of_apply,
        Mat.mul_apply]
      ring
    have hR : (g₁.val * B * g₁.val.transpose) i j =
        g₁.val i 1 * g₁.val j 3 + g₁.val j 1 * g₁.val i 3 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, B, Matrix.of_apply]
      simp; ring
    rw [hL, hR, hmul, hp i j]
  have hAB : A = B := by
    have h1 : g₁⁻¹.val * g₁.val = 1 := congrArg Subtype.val (inv_mul_cancel g₁)
    have h1t : g₁.val.transpose * (g₁⁻¹.val).transpose = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    have hm := congrArg (fun M => g₁⁻¹.val * M * (g₁⁻¹.val).transpose) hmat
    calc A = (g₁⁻¹.val * g₁.val) * A * (g₁.val.transpose * (g₁⁻¹.val).transpose) := by
            rw [h1, h1t, Matrix.one_mul, Matrix.mul_one]
      _ = g₁⁻¹.val * (g₁.val * A * g₁.val.transpose) * (g₁⁻¹.val).transpose := by
            simp only [Matrix.mul_assoc]
      _ = g₁⁻¹.val * (g₁.val * B * g₁.val.transpose) * (g₁⁻¹.val).transpose := hm
      _ = (g₁⁻¹.val * g₁.val) * B * (g₁.val.transpose * (g₁⁻¹.val).transpose) := by
            simp only [Matrix.mul_assoc]
      _ = B := by rw [h1, h1t, Matrix.one_mul, Matrix.mul_one]
  exact ⟨fun i => congrFun hveq i, fun i j => congrFun (congrFun hAB i) j⟩

theorem orbMap_right_fixed_stab {R : Type} [CommRing R] [Algebra K R]
    (g : (group K).Point R) (c d e f : R) (b : B' K) :
    (g * (points K R).symm (stabMat K c d e f)).eval (orbMap K b) = g.eval (orbMap K b) := by
  let φ₁ : B' K →ₐ[K] R := (g * (points K R).symm (stabMat K c d e f)).eval.comp (orbMap K)
  let φ₂ : B' K →ₐ[K] R := g.eval.comp (orbMap K)
  suffices h : φ₁ = φ₂ from DFunLike.congr_fun h b
  have h2 : (2 : R) = 0 := two_eq_zero_alg K
  obtain ⟨h01, h11, h21, h31, h03, h13, h23, h33⟩ := stabMat_col1_col3 K c d e f
  have hcol (i : Fin 4) :
      (points K R (g * (points K R).symm (stabMat K c d e f))).val i 1 =
        (points K R g).val i 1 * (1 + c) + (points K R g).val i 3 * c ∧
      (points K R (g * (points K R).symm (stabMat K c d e f))).val i 3 =
        (points K R g).val i 1 * c + (points K R g).val i 3 * (1 + c) := by
    rw [map_mul, MulEquiv.apply_symm_apply]
    constructor <;>
      (rw [Mat.mul_apply]; simp [h01, h11, h21, h31, h03, h13, h23, h33])
  apply B'_hom_ext K
  · intro i
    change (g * (points K R).symm (stabMat K c d e f)).eval (orbMap K (vB K i)) =
      g.eval (orbMap K (vB K i))
    rw [orbMap_vB, orbV_eval, orbV_eval, (hcol i).1, (hcol i).2]
    linear_combination ((points K R g).val i 1 + (points K R g).val i 3) * c * h2
  · intro i j _
    change (g * (points K R).symm (stabMat K c d e f)).eval (orbMap K (pB K i j)) =
      g.eval (orbMap K (pB K i j))
    rw [orbMap_pB, orbP_eval, orbP_eval, (hcol i).1, (hcol i).2, (hcol j).1, (hcol j).2]
    linear_combination
      ((points K R g).val i 1 * (points K R g).val j 1 * c * (1 + c) +
       (points K R g).val i 3 * (points K R g).val j 3 * c * (1 + c) +
       (points K R g).val i 1 * (points K R g).val j 3 * (c + c ^ 2) +
       (points K R g).val j 1 * (points K R g).val i 3 * (c + c ^ 2)) * h2

private theorem X_lieSym_val :
    (lieSymEquiv K (X_lie K)).val =
      (Matrix.single 1 1 (1 : K) + Matrix.single 3 3 (1 : K) : Matrix (Fin 4) (Fin 4) K) := by
  change (lieEquiv K (X_lie K)).val * J K = _
  rw [X_lie_val]
  ext i j
  rw [mul_J_apply_alg K]
  fin_cases i <;> fin_cases j <;> simp [swap]

theorem mem_stabilizer_X_iff (g : (group K).Point K) :
    g ∈ ((group K).coneAction (reductive K).smooth).stabilizer
        (coneEval (X_lie K) (X_rsq K)) ↔
      FixesPair K (points K K g) := by
  let Y := (group K).coneAction (reductive K).smooth
  let y := coneEval (X_lie K) (X_rsq K)
  have hiff : g ∈ Y.stabilizer y ↔
      (points K K g).val * (lieSymEquiv K (X_lie K)).val * (points K K g).val.transpose =
        (lieSymEquiv K (X_lie K)).val := by
    have hact_eq : y.comp (Y.act g⁻¹) =
        coneEval (localAd g (X_lie K)) (by rw [localAd_sq, X_rsq, map_zero]) :=
      (coneEval_translate (reductive K).smooth (X_lie K) (X_rsq K) g _ rfl).symm
    rw [← Subgroup.inv_mem_iff, Y.mem_stabilizer, ← lieSym_conj_inv]
    constructor
    · intro h
      have h' : (conjugate g⁻¹).tangent (X_lie K) = X_lie K := by
        apply (lieSymEquiv K).injective; apply Subtype.ext; ext i j
        rw [lieSymEquiv_apply, lieSymEquiv_apply]
        have he := DFunLike.congr_fun (hact_eq.symm.trans h) ((group K).polyD.restrict (Z K i j))
        rw [coneEval_poly] at he
        exact he.trans (coneEval_poly (X_lie K) (X_rsq K) (Z K i j))
      rw [h']
    · intro h
      have h' : localAd g (X_lie K) = X_lie K :=
        (lieSymEquiv K).injective (Subtype.ext h)
      exact (coneEval_translate (reductive K).smooth (X_lie K) (X_rsq K) g (X_rsq K) h').symm
  rw [hiff, X_lieSym_val]
  let S : Matrix (Fin 4) (Fin 4) K := Matrix.single 1 1 1 + Matrix.single 3 3 1
  have hprod (i j : Fin 4) :
      ((points K K g).val * S * (points K K g).val.transpose) i j =
      (points K K g).val i 1 * (points K K g).val j 1 +
      (points K K g).val i 3 * (points K K g).val j 3 := by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply,
      Fin.sum_univ_four]
    simp
  constructor
  · intro heq
    have hent (i j : Fin 4) :
        (points K K g).val i 1 * (points K K g).val j 1 +
        (points K K g).val i 3 * (points K K g).val j 3 = S i j := by
      rw [← hprod i j]; exact congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M i j) heq
    set a : Fin 4 → K := fun i => (points K K g).val i 1
    set b : Fin 4 → K := fun i => (points K K g).val i 3
    have hsq_eq (u w : K) (h : u * u + w * w = 0) : u = w := by
      have hsq : (u + w) ^ 2 = 0 := by rw [CharTwo.add_sq, pow_two, pow_two]; exact h
      exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hsq_one (u w : K) (h : u * u + w * w = 1) : u + w = 1 := by
      have hsq : (u + w + 1) ^ 2 = 0 := by
        rw [CharTwo.add_sq, CharTwo.add_sq, one_pow, pow_two, pow_two, h, CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have ha0 : a 0 = b 0 := hsq_eq _ _ (by simpa [S] using hent 0 0)
    have ha2 : a 2 = b 2 := hsq_eq _ _ (by simpa [S] using hent 2 2)
    have ha1 : a 1 + b 1 = 1 := hsq_one _ _ (by simpa [S] using hent 1 1)
    have ha3 : a 3 + b 3 = 1 := hsq_one _ _ (by simpa [S] using hent 3 3)
    have hb0 : b 0 = 0 := by
      have h01 : a 0 * a 1 + b 0 * b 1 = 0 := by simpa [S, a, b] using hent 0 1
      rw [ha0, ← mul_add, ha1, mul_one] at h01; exact h01
    have hb2 : b 2 = 0 := by
      have h21 : a 2 * a 1 + b 2 * b 1 = 0 := by simpa [S, a, b] using hent 2 1
      rw [ha2, ← mul_add, ha1, mul_one] at h21; exact h21
    have ha0' : a 0 = 0 := ha0.trans hb0
    have ha2' : a 2 = 0 := ha2.trans hb2
    have h13 : a 1 * b 3 + a 3 * b 1 = 1 := by
      have h13' : a 1 * a 3 + b 1 * b 3 = 0 := by simpa [S, a, b] using hent 1 3
      have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
      have hb13 : b 1 + b 3 = 1 := by
        linear_combination -h13' + a 3 * ha1 + (1 - b 1) * ha3 + b 1 * b 3 * h2
      linear_combination b 3 * ha1 + b 1 * ha3 + hb13 - b 1 * b 3 * h2
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;> simp [a, b, ha0', hb0, ha1, ha2', hb2, ha3]
    · fin_cases i <;> fin_cases j <;>
        simp [a, b, ha0', hb0, ha2', hb2, CharTwo.add_self_eq_zero]
      · exact h13
      · rw [add_comm]; exact h13
  · intro hfix
    obtain ⟨c, d, e, f, hmat⟩ := (fixesPair_iff_stabMat K (points K K g)).mp hfix
    rw [hmat]
    obtain ⟨h01, h11, h21, h31, h03, h13, h23, h33⟩ := stabMat_col1_col3 K c d e f
    ext i j
    have hmul' : ((stabMat K c d e f).val * S * (stabMat K c d e f).val.transpose) i j =
        (stabMat K c d e f).val i 1 * (stabMat K c d e f).val j 1 +
        (stabMat K c d e f).val i 3 * (stabMat K c d e f).val j 3 := by
      simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply,
        Fin.sum_univ_four]; simp
    change ((stabMat K c d e f).val * S * (stabMat K c d e f).val.transpose) i j = S i j
    rw [hmul']
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    fin_cases i <;> fin_cases j <;> simp [S, h01, h11, h21, h31, h03, h13, h23, h33]
    · linear_combination (c + c ^ 2) * h2
    · linear_combination c * (1 + c) * h2
    · linear_combination c * (1 + c) * h2
    · linear_combination (c + c ^ 2) * h2

/-- Over any infinite char-2 field, the opposite unipotent radical `(oppFlag K).Uminus`
equals `Stab(v_*, p_*) = stabilizer(X_lie)`. -/
theorem mem_oppFlag_Uminus_iff [Infinite K] (g : (group K).Point K) :
    g ∈ (oppFlag K).Uminus ↔ FixesPair K (points K K g) := by
  have hconj (x : (group K).Point K) :
      points K K ((h0Iso K).hom.point x) = h0Mat K * points K K x * h0Mat K := by
    change points K K ((conjugate (h0Pt K)).point x) = _
    rw [conjugate_point, map_mul, map_mul, map_inv,
      show points K K (base K (h0Pt K)) = h0Mat K from MulEquiv.apply_symm_apply _ _, h0Mat_inv]
  have hlower_uni (h : (group K).Point K) :
      h ∈ (stdFlag K).Uminus ↔ ∃ c d e f : K, points K K h = lowerUniMat K c d e f := by
    constructor
    · rintro ⟨hlow, n, hpow⟩
      have hdiag (i : Fin 4) : (points K K h).val i i = 1 := by
        have hdiag_pow (k : ℕ) : (points K K (h ^ k)).val i i = (points K K h).val i i ^ k := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, map_mul, Mat.coe_mul, Matrix.mul_apply, pow_succ, ← ih]
            rw [Finset.sum_eq_single i]
            · intro j _ hji
              rcases lt_or_gt_of_ne (show ord i ≠ ord j from by
                fin_cases i <;> fin_cases j <;> simp_all [ord]) with ho | ho
              · rw [((stdFlag K).minus.pow_mem hlow k) i j ho, zero_mul]
              · rw [hlow j i ho, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
        have h1 : (points K K h).val i i ^ (2 ^ n) = 1 := by
          rw [← hdiag_pow (2 ^ n), hpow, map_one, Mat.coe_one, Matrix.one_apply_eq]
        have hsub : ((points K K h).val i i + 1) ^ (2 ^ n) = 0 := by
          have : ∀ m : ℕ, ((points K K h).val i i + 1) ^ (2 ^ m) =
              (points K K h).val i i ^ (2 ^ m) + 1 := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ, pow_mul, ihm, CharTwo.add_sq, ← pow_mul, one_pow]
          rw [this n, h1, CharTwo.add_self_eq_zero]
        exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      have hsymp (a b : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M a b) (points K K h).prop
      have h20 : (points K K h).val 2 0 = (points K K h).val 1 3 := by
        have e := hsymp 0 3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
          swap, hlow 0 3 (by decide), hlow 2 3 (by decide), hdiag 0, hdiag 3] at e
        simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, add_zero, zero_add,
          mul_one, one_mul] at e
        exact CharTwo.add_eq_zero.mp (by rw [← e]; ring)
      have h12 : (points K K h).val 1 2 =
          (points K K h).val 3 0 + (points K K h).val 1 3 * (points K K h).val 3 2 := by
        have e := hsymp 0 2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K,
          swap, hlow 0 2 (by decide), hdiag 0, hdiag 2, h20] at e
        simp only [ite_true, ite_false, Fin.reduceEq, mul_zero, add_zero, zero_add,
          mul_one, one_mul] at e
        exact CharTwo.add_eq_zero.mp (by rw [← e]; ring)
      refine ⟨(points K K h).val 1 3, (points K K h).val 1 0, (points K K h).val 3 2,
        (points K K h).val 3 0, Mat.ext fun i j => ?_⟩
      rw [lowerUniMat_val]
      fin_cases i <;> fin_cases j <;>
        simp [hdiag 0, hdiag 1, hdiag 2, hdiag 3, h20, h12,
          hlow 0 1 (by decide), hlow 0 2 (by decide), hlow 0 3 (by decide),
          hlow 2 1 (by decide), hlow 2 3 (by decide), hlow 3 1 (by decide)]
    · rintro ⟨c, d, e, f, hmat⟩
      refine ⟨fun i j hij => ?_, 2, ?_⟩
      · rw [hmat, lowerUniMat_val]
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
      · apply (points K K).injective
        rw [map_pow, map_one, hmat]
        have hsq : lowerUniMat K c d e f * lowerUniMat K c d e f =
            lowerUniMat K 0 (c ^ 2 * e) 0 (c * e) := by
          have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
          apply Mat.ext; intro i j
          rw [Mat.mul_apply, lowerUniMat_val, lowerUniMat_val]
          fin_cases i <;> fin_cases j <;> simp
          · linear_combination c * f * h2
          · linear_combination f * h2
        rw [show (2 ^ 2 : ℕ) = 4 by rfl, show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two, hsq]
        apply Mat.ext; intro i j
        rw [Mat.mul_apply, lowerUniMat_val, Mat.coe_one, Matrix.one_apply]
        fin_cases i <;> fin_cases j <;> simp
  rw [fixesPair_iff_stabMat]
  constructor
  · rintro ⟨hg, n, hpow⟩
    have hpre : (h0Iso K).inv.point g ∈ (stdFlag K).Uminus := by
      refine ⟨?_, n, by rw [← map_pow, hpow, map_one]⟩
      have h1 := ((h0Iso K).move_minus (stdFlag K) ((h0Iso K).inv.point g)).mp
      rw [(h0Iso K).hom_point] at h1
      exact h1 hg
    obtain ⟨c, d, e, f, hm⟩ := (hlower_uni _).mp hpre
    refine ⟨c, d, e, f, ?_⟩
    have hg' : g = (h0Iso K).hom.point ((h0Iso K).inv.point g) := ((h0Iso K).hom_point g).symm
    rw [hg', hconj, hm, stabMat]
    rfl
  · rintro ⟨c, d, e, f, hmat⟩
    let h := (points K K).symm (lowerUniMat K c d e f)
    have hmem : h ∈ (stdFlag K).Uminus :=
      (hlower_uni h).mpr ⟨c, d, e, f, MulEquiv.apply_symm_apply _ _⟩
    have hg_eq : g = (h0Iso K).hom.point h := by
      apply (points K K).injective
      rw [hconj, hmat, stabMat, show points K K h = lowerUniMat K c d e f from
        MulEquiv.apply_symm_apply _ _]
      rfl
    rw [hg_eq]
    obtain ⟨hlow, n, hpow⟩ := hmem
    exact ⟨((h0Iso K).move_minus (stdFlag K) h).mpr hlow, n, by rw [← map_pow, hpow, map_one]⟩

theorem stabilizer_X_eq_oppFlag_Uminus [Infinite K] :
    (((group K).coneAction (reductive K).smooth).stabilizer
        (coneEval (X_lie K) (X_rsq K)) : Set ((group K).Point K)) =
      (oppFlag K).Uminus := by
  ext g
  exact (mem_stabilizer_X_iff K g).trans (mem_oppFlag_Uminus_iff K g).symm

/-- Every element in the image of `orbMap K` lies in the invariant ring `R_X`. -/
theorem orbMap_mem_reducedRight [IsAlgClosed K] (b : B' K) :
    orbMap K b ∈ ((group K).coneAction (reductive K).smooth).reducedRight
      (coneEval (X_lie K) (X_rsq K)) := by
  let Y := (group K).coneAction (reductive K).smooth
  let y := coneEval (X_lie K) (X_rsq K)
  rw [Y.reducedRight_eq y ((group K).separating_of_smooth (reductive K).smooth),
    AffineGroup.mem_rightInvariants]
  intro h hh
  obtain ⟨c, d, e, f, hmat⟩ := (fixesPair_iff_stabMat K (points K K h)).mp
    ((mem_stabilizer_X_iff K h).mp hh)
  apply (group K).separating_of_smooth (reductive K).smooth
  intro g
  change (group K).regular ((group K).regularR h (orbMap K b)) g = g.eval (orbMap K b)
  rw [(group K).regular_right]
  have hh' : h = (points K K).symm (stabMat K c d e f) :=
    (points K K).injective (hmat.trans (MulEquiv.apply_symm_apply _ _).symm)
  rw [hh']
  exact orbMap_right_fixed_stab K g c d e f b

/-- `orbMap K` codomain-restricted to the orbit invariant ring `R_X`. -/
def orbMapR [IsAlgClosed K] :
    B' K →ₐ[K]
      ((group K).coneAction (reductive K).smooth).reducedRight
        (coneEval (X_lie K) (X_rsq K)) :=
  (orbMap K).codRestrict _ (orbMap_mem_reducedRight K)

/-! ## Untwisted presentation map and exact pullback formula -/

private theorem untwist_lin_rel :
    Untwist.of K (group K).H (pH K 0 1) + Untwist.of K (group K).H (pH K 2 3) = 0 := by
  have h : pH K 0 1 + pH K 2 3 = 0 := by
    rw [← presH_pB, ← presH_pB, ← map_add, pB_01_add_23, map_zero]
  rw [← map_add, h, map_zero]

private theorem untwist_cubic_rel (i j l : Fin 4)
    (h : vCls K i * pCls K j l + vCls K j * pCls K i l + vCls K l * pCls K i j = 0) :
    Untwist.of K (group K).H (vH K i) * Untwist.of K (group K).H (pH K j l) +
    Untwist.of K (group K).H (vH K j) * Untwist.of K (group K).H (pH K i l) +
    Untwist.of K (group K).H (vH K l) * Untwist.of K (group K).H (pH K i j) = 0 := by
  have hH : vH K i * pH K j l + vH K j * pH K i l + vH K l * pH K i j = 0 := by
    have he := congrArg (group K).comparison.symm h
    simpa [vH, pH] using he
  rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, hH, map_zero]

private theorem untwist_quartic_rel :
    Untwist.of K (group K).H (pH K 0 1) * Untwist.of K (group K).H (pH K 2 3) +
    Untwist.of K (group K).H (pH K 0 2) * Untwist.of K (group K).H (pH K 1 3) +
    Untwist.of K (group K).H (pH K 0 3) * Untwist.of K (group K).H (pH K 1 2) = 0 := by
  have hH : pH K 0 1 * pH K 2 3 + pH K 0 2 * pH K 1 3 + pH K 0 3 * pH K 1 2 = 0 := by
    have he := congrArg (group K).comparison.symm (quartic_rel K)
    simpa [pH] using he
  rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, hH, map_zero]

/-- The untwisted presentation map `B' K →ₐ[K] Untwist K (group K).H`,
sending `vB i ↦ Untwist.of (vH i)` and `pB i j ↦ Untwist.of (pH i j)`. -/
def presUntwistH : B' K →ₐ[K] Untwist K (group K).H :=
  liftB' K
    (fun i => Untwist.of K (group K).H (vH K i))
    (fun i j => Untwist.of K (group K).H (pH K i j))
    (untwist_lin_rel K)
    (untwist_cubic_rel K 0 1 2 (cubic_rel_012 K))
    (untwist_cubic_rel K 0 1 3 (cubic_rel_013 K))
    (untwist_cubic_rel K 0 2 3 (cubic_rel_023 K))
    (untwist_cubic_rel K 1 2 3 (cubic_rel_123 K))
    (untwist_quartic_rel K)

theorem presUntwistH_vB (i : Fin 4) :
    presUntwistH K (vB K i) = Untwist.of K (group K).H (vH K i) :=
  liftB'_vB K _ _ _ _ _ _ _ _ i

theorem presUntwistH_pB (i j : Fin 4) :
    presUntwistH K (pB K i j) = Untwist.of K (group K).H (pH K i j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact liftB'_pB K _ _ _ _ _ _ _ _ hlt
  · rw [pB_diag, map_zero, pH, pCls_diag, map_zero, map_zero]
  · rw [pB_symm, pH, pCls_symm]; exact liftB'_pB K _ _ _ _ _ _ _ _ hgt

theorem orbitAt_Z (i j : Fin 4) :
    ((group K).coneAction (reductive K).smooth).orbitAt
        (coneEval (X_lie K) (X_rsq K)) ((group K).polyD.restrict (Z K i j)) =
      entry K i 1 * entry K j 1 + entry K i 3 * entry K j 3 := by
  let Y := (group K).coneAction (reductive K).smooth
  let y := coneEval (X_lie K) (X_rsq K)
  have hoc : (group K).generic.eval (Y.orbitAt y ((group K).polyD.restrict (Z K i j))) =
      (Y.point ((Algebra.ofId K (Coord K)).comp y) (group K).generic⁻¹)
        ((group K).polyD.restrict (Z K i j)) :=
    DFunLike.congr_fun (Y.orbitAt_comp y (group K).generic) ((group K).polyD.restrict (Z K i j))
  change (group K).generic.eval (Y.orbitAt y ((group K).polyD.restrict (Z K i j))) = _
  rw [hoc]
  change (group K).vector ((Y.point ((Algebra.ofId K (Coord K)).comp y)
    (group K).generic⁻¹).comp (group K).polyD.restrict) (entry K i (swap j)) = _
  rw [(group K).cone_point (reductive K).smooth, adj_entry, inv_inv]
  have htan : (tangent K (Coord K) (((Algebra.ofId K (Coord K)).comp y).comp
      (group K).polyD.restrict)).val =
      Matrix.single 1 0 (1 : Coord K) + Matrix.single 3 2 (1 : Coord K) := by
    ext a b
    change algebraMap K (Coord K) (y ((group K).polyD.restrict (zJet K a b))) = _
    rw [coneEval_poly, at_jet]
    change algebraMap K (Coord K) ((lieEquiv K (X_lie K)).val a b) = _
    rw [X_lie_val]
    fin_cases a <;> fin_cases b <;> simp
  rw [htan]
  have hgen : points K (Coord K) (group K).generic = generic K := Mat.ext fun _ _ => rfl
  have hgen_inv : (points K (Coord K) (group K).generic⁻¹).val =
      J (Coord K) * (generic K).val.transpose * J (Coord K) := by
    rw [map_inv, hgen]
    have : CharP (Coord K) 2 := coord_char K
    exact Mat.coe_inv_charTwo (generic K)
  rw [hgen, hgen_inv]
  have hmid :
      (generic K).val * (Matrix.single 1 0 (1 : Coord K) + Matrix.single 3 2 (1 : Coord K)) *
        (J (Coord K) * (generic K).val.transpose * J (Coord K)) =
      (generic K).val * (Matrix.single 1 1 (1 : Coord K) + Matrix.single 3 3 (1 : Coord K)) *
        (generic K).val.transpose * J (Coord K) := by
    have hXJ :
        (Matrix.single 1 0 (1 : Coord K) + Matrix.single 3 2 (1 : Coord K)) * J (Coord K) =
        Matrix.single 1 1 (1 : Coord K) + Matrix.single 3 3 (1 : Coord K) := by
      ext a b
      rw [mul_J_apply_alg K]
      fin_cases a <;> fin_cases b <;> simp [swap]
    calc
      (generic K).val * (Matrix.single 1 0 1 + Matrix.single 3 2 1) *
          (J (Coord K) * (generic K).val.transpose * J (Coord K))
          = (generic K).val * ((Matrix.single 1 0 1 + Matrix.single 3 2 1) * J (Coord K)) *
              (generic K).val.transpose * J (Coord K) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hXJ]
  rw [hmid, mul_J_apply_alg K, swap_swap]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply,
    Fin.sum_univ_four, generic_entry]
  simp

theorem pullOrbit_vH (i : Fin 4) :
    ((group K).coneAction (reductive K).smooth).pullOrbit
        (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth) (vH K i) =
      (orbV K i) ^ 2 := by
  rw [AlgebraAction.pullOrbit_apply]
  have hev : (((group K).evalHFirst (reductive K).smooth) (vH K i)).val =
      (group K).polyD.restrict (vPoly K i) := by
    change (group K).evalH (vH K i) = _
    rw [(group K).evalH_compare, vH, AlgEquiv.apply_symm_apply, vCls, Differential.eval_cls]
    rfl
  rw [hev, vPoly, orbitAt_Z]
  have h2 : (2 : Coord K) = 0 := two_eq_zero_alg K
  rw [orbV]; linear_combination -(entry K i 1 * entry K i 3) * h2

theorem pullOrbit_pH (i j : Fin 4) :
    ((group K).coneAction (reductive K).smooth).pullOrbit
        (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth) (pH K i j) =
      (orbP K i j) ^ 2 := by
  rw [AlgebraAction.pullOrbit_apply]
  have hev : (((group K).evalHFirst (reductive K).smooth) (pH K i j)).val =
      (group K).polyD.restrict (pPoly K i j) := by
    change (group K).evalH (pH K i j) = _
    rw [(group K).evalH_compare, pH, AlgEquiv.apply_symm_apply, pCls, Differential.eval_cls]
    rfl
  rw [hev, pPoly, map_add, map_mul, map_pow, map_add, map_mul, map_pow,
    orbitAt_Z, orbitAt_Z, orbitAt_Z]
  have h2 : (2 : Coord K) = 0 := two_eq_zero_alg K
  rw [orbP]
  linear_combination
    ((entry K i 1 * entry K j 1) ^ 2 + (entry K i 3 * entry K j 3) ^ 2) * h2

private theorem pull_presUntwistH_eq (f : (group K).H →ₐ[K] Coord K)
    (hv : ∀ i : Fin 4, f (vH K i) = (orbV K i) ^ 2)
    (hp : ∀ i j : Fin 4, i < j → f (pH K i j) = (orbP K i j) ^ 2)
    (b : B' K) :
    f (Untwist.val (presUntwistH K b)) = (orbMap K b) ^ 2 := by
  have : CharP (Coord K) 2 := coord_char K
  let lhs : B' K →ₐ[K] Untwist K (Coord K) :=
    { toFun := fun x => Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K x)))
      map_one' := by
        change Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K 1))) = Untwist.of K (Coord K) 1
        rw [map_one (presUntwistH K)]
        exact congrArg (Untwist.of K (Coord K)) (map_one f)
      map_mul' := fun x y => by
        change Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K (x * y)))) =
          Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K x)) * f (Untwist.val (presUntwistH K y)))
        rw [map_mul (presUntwistH K)]
        exact congrArg (Untwist.of K (Coord K)) (map_mul f _ _)
      map_zero' := by
        change Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K 0))) = Untwist.of K (Coord K) 0
        rw [map_zero (presUntwistH K)]
        exact congrArg (Untwist.of K (Coord K)) (map_zero f)
      map_add' := fun x y => by
        change Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K (x + y)))) =
          Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K x)) + f (Untwist.val (presUntwistH K y)))
        rw [map_add (presUntwistH K)]
        exact congrArg (Untwist.of K (Coord K)) (map_add f _ _)
      commutes' := fun c => by
        change Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K (algebraMap K (B' K) c)))) =
          Untwist.of K (Coord K) (algebraMap K (Coord K) (c ^ 2))
        rw [AlgHom.commutes (presUntwistH K), Untwist.algebraMap_eq, Untwist.val_of,
          AlgHom.commutes f] }
  let rhs : B' K →ₐ[K] Untwist K (Coord K) :=
    { toFun := fun x => Untwist.of K (Coord K) ((orbMap K x) ^ 2)
      map_one' := by
        change Untwist.of K (Coord K) ((orbMap K 1) ^ 2) = Untwist.of K (Coord K) 1
        rw [map_one (orbMap K), one_pow]
      map_mul' := fun x y => by
        change Untwist.of K (Coord K) ((orbMap K (x * y)) ^ 2) =
          Untwist.of K (Coord K) ((orbMap K x) ^ 2 * (orbMap K y) ^ 2)
        rw [map_mul (orbMap K), mul_pow]
      map_zero' := by
        change Untwist.of K (Coord K) ((orbMap K 0) ^ 2) = Untwist.of K (Coord K) 0
        rw [map_zero (orbMap K), zero_pow (by decide)]
      map_add' := fun x y => by
        change Untwist.of K (Coord K) ((orbMap K (x + y)) ^ 2) =
          Untwist.of K (Coord K) ((orbMap K x) ^ 2 + (orbMap K y) ^ 2)
        rw [map_add (orbMap K), CharTwo.add_sq]
      commutes' := fun c => by
        change Untwist.of K (Coord K) ((orbMap K (algebraMap K (B' K) c)) ^ 2) =
          Untwist.of K (Coord K) (algebraMap K (Coord K) (c ^ 2))
        rw [AlgHom.commutes (orbMap K), ← map_pow] }
  have heq : lhs = rhs := B'_hom_ext K
    (fun i => by
      change Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K (vB K i)))) =
        Untwist.of K (Coord K) ((orbMap K (vB K i)) ^ 2)
      rw [presUntwistH_vB, Untwist.val_of, orbMap_vB, hv i])
    (fun i j hij => by
      change Untwist.of K (Coord K) (f (Untwist.val (presUntwistH K (pB K i j)))) =
        Untwist.of K (Coord K) ((orbMap K (pB K i j)) ^ 2)
      rw [presUntwistH_pB, Untwist.val_of, orbMap_pB, hp i j hij])
  exact (Untwist.of K (Coord K)).injective (DFunLike.congr_fun heq b)

theorem pullOrbit_presUntwistH (b : B' K) :
    ((group K).coneAction (reductive K).smooth).pullOrbit
        (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth)
        (Untwist.val (presUntwistH K b)) =
      (orbMap K b) ^ 2 :=
  pull_presUntwistH_eq K _ (pullOrbit_vH K) (fun i j _ => pullOrbit_pH K i j) b

/-! ## Explicit symplectic local sections `sec₁` over `D(f01)` and `sec₂` over `D(f42)` -/

/-- Given vectors `v, w, c, u : Fin 4 → R` over a char-2 `K`-algebra `R` with
`⟨v, w⟩ = 0`, `⟨c, v⟩ = 1`, `⟨c, w⟩ = 0`, `⟨u, w⟩ = 1`, build the symplectic matrix
with columns `[c | v + w | u + ⟨u, v⟩ • c + ⟨c, u⟩ • v + c | w]`. -/
def sympBasisOfPair {R : Type} [CommRing R] [Algebra K R]
    (v w c u : Fin 4 → R)
    (hvw : sympForm v w = 0) (hcv : sympForm c v = 1)
    (hcw : sympForm c w = 0) (huw : sympForm u w = 1) : Mat R :=
  let d : Fin 4 → R := fun i => u i + sympForm u v * c i + sympForm c u * v i + c i
  let col : Fin 4 → Fin 4 → R := fun j =>
    match j with
    | 0 => c
    | 1 => fun i => v i + w i
    | 2 => d
    | 3 => w
  ⟨Matrix.of fun i j => col j i, by
    have h2 : (2 : R) = 0 := two_eq_zero_alg K
    have hform (x y : Fin 4 → R) :
        (∑ r : Fin 4, (∑ k : Fin 4, x k * J R k r) * y r) = sympForm x y := by
      simp [Fin.sum_univ_four, J_apply_alg K, swap, sympForm]
      linear_combination (x 1 * y 0 + x 3 * y 2) * h2
    have haddL (x y z : Fin 4 → R) : sympForm (fun i => x i + y i) z = sympForm x z + sympForm y z := by
      unfold sympForm; ring
    have haddR (x y z : Fin 4 → R) : sympForm x (fun i => y i + z i) = sympForm x y + sympForm x z := by
      unfold sympForm; ring
    have hsmulL (a : R) (x z : Fin 4 → R) : sympForm (fun i => a * x i) z = a * sympForm x z := by
      unfold sympForm; ring
    have hsmulR (a : R) (x z : Fin 4 → R) : sympForm x (fun i => a * z i) = a * sympForm x z := by
      unfold sympForm; ring
    have hsym (x y : Fin 4 → R) : sympForm x y = sympForm y x := by
      rw [sympForm_skew]; linear_combination -sympForm y x * h2
    have hcd : sympForm c d = 0 := by
      change sympForm c (fun i => u i + sympForm u v * c i + sympForm c u * v i + c i) = 0
      rw [haddR, haddR, haddR, hsmulR, hsmulR, sympForm_self, hcv]
      linear_combination sympForm c u * h2
    ext a b
    have hent : ((Matrix.of fun i j => col j i).transpose * J R * (Matrix.of fun i j => col j i)) a b =
        sympForm (col a) (col b) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact hform (col a) (col b)
    rw [hent, J_apply_alg K]
    have hdv1 : sympForm d v = 1 := by
      change sympForm (fun i => u i + sympForm u v * c i + sympForm c u * v i + c i) v = 1
      rw [haddL, haddL, haddL, hsmulL, hsmulL, sympForm_self, hcv]
      linear_combination sympForm u v * h2
    have hdw1 : sympForm d w = 1 := by
      change sympForm (fun i => u i + sympForm u v * c i + sympForm c u * v i + c i) w = 1
      rw [haddL, haddL, haddL, hsmulL, hsmulL, huw, hcw, hvw]
      ring
    have h01 : sympForm (col 0) (col 1) = 1 := by
      change sympForm c (fun i => v i + w i) = 1
      rw [haddR, hcv, hcw, add_zero]
    have h02 : sympForm (col 0) (col 2) = 0 := hcd
    have h03 : sympForm (col 0) (col 3) = 0 := hcw
    have h12 : sympForm (col 1) (col 2) = 0 := by
      change sympForm (fun i => v i + w i) d = 0
      rw [haddL, hsym v d, hsym w d, hdv1, hdw1]
      linear_combination h2
    have h13 : sympForm (col 1) (col 3) = 0 := by
      change sympForm (fun i => v i + w i) w = 0
      rw [haddL, hvw, sympForm_self, add_zero]
    have h23 : sympForm (col 2) (col 3) = 1 := hdw1
    fin_cases a <;> fin_cases b <;> simp [swap, sympForm_self, h01, h02, h03, h12, h13, h23,
      hsym (col 1) (col 0), hsym (col 2) (col 0), hsym (col 3) (col 0),
      hsym (col 2) (col 1), hsym (col 3) (col 1), hsym (col 3) (col 2)]⟩

private theorem sympBasisOfPair_col1 {R : Type} [CommRing R] [Algebra K R]
    (v w c u : Fin 4 → R) (hvw hcv hcw huw) (i : Fin 4) :
    (sympBasisOfPair K v w c u hvw hcv hcw huw).val i 1 = v i + w i := rfl

private theorem sympBasisOfPair_col3 {R : Type} [CommRing R] [Algebra K R]
    (v w c u : Fin 4 → R) (hvw hcv hcw huw) (i : Fin 4) :
    (sympBasisOfPair K v w c u hvw hcv hcw huw).val i 3 = w i := rfl

private theorem exists_sec1 :
    ∃ sec : Coord K →ₐ[K] Localization.Away (f01 K),
      sec.comp (orbMap K) = IsScalarTower.toAlgHom K (B' K) (Localization.Away (f01 K)) := by
  let L₁ := Localization.Away (f01 K)
  let ι : B' K →ₐ[K] L₁ := IsScalarTower.toAlgHom K (B' K) L₁
  have h2 : (2 : L₁) = 0 := two_eq_zero_alg K
  have hprod : IsUnit (ι (vB K 0) * ι (pB K 0 1)) := by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (f01 K)
  obtain ⟨u0, hu0⟩ := isUnit_of_mul_isUnit_left hprod
  obtain ⟨up, hup⟩ := isUnit_of_mul_isUnit_right hprod
  let v0i : L₁ := (u0⁻¹ : L₁ˣ)
  let p01i : L₁ := (up⁻¹ : L₁ˣ)
  have hv0i : v0i * ι (vB K 0) = 1 := by rw [← hu0]; exact u0.inv_val
  have hp01i : p01i * ι (pB K 0 1) = 1 := by rw [← hup]; exact up.inv_val
  let v : Fin 4 → L₁ := fun i => ι (vB K i)
  let w : Fin 4 → L₁ := ![0, v0i * ι (pB K 0 1), v0i * ι (pB K 0 2), v0i * ι (pB K 0 3)]
  let c : Fin 4 → L₁ := ![0, v0i, 0, 0]
  let u : Fin 4 → L₁ := ![p01i * ι (vB K 0), 0, 0, 0]
  have hlin : ι (pB K 0 1) + ι (pB K 2 3) = 0 := by rw [← map_add, pB_01_add_23, map_zero]
  have hc012 : ι (vB K 0) * ι (pB K 1 2) + ι (vB K 1) * ι (pB K 0 2) +
      ι (vB K 2) * ι (pB K 0 1) = 0 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, B'_cubic_012, map_zero]
  have hc013 : ι (vB K 0) * ι (pB K 1 3) + ι (vB K 1) * ι (pB K 0 3) +
      ι (vB K 3) * ι (pB K 0 1) = 0 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, B'_cubic_013, map_zero]
  have hc023 : ι (vB K 0) * ι (pB K 2 3) + ι (vB K 2) * ι (pB K 0 3) +
      ι (vB K 3) * ι (pB K 0 2) = 0 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, B'_cubic_023, map_zero]
  have hvw : sympForm v w = 0 := by
    simp only [sympForm, v, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination
      ι (pB K 0 1) * hv0i - ι (pB K 2 3) * hv0i + v0i * hc023 + hlin -
      v0i * ι (vB K 3) * ι (pB K 0 2) * h2 - ι (pB K 2 3) * h2
  have hcv : sympForm c v = 1 := by
    simp only [sympForm, c, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hv0i - h2
  have hcw : sympForm c w = 0 := by
    simp only [sympForm, c, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have huw : sympForm u w = 1 := by
    simp only [sympForm, u, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination p01i * ι (pB K 0 1) * hv0i + hp01i
  let M : Mat L₁ := sympBasisOfPair K v w c u hvw hcv hcw huw
  let sec : Coord K →ₐ[K] L₁ := ((points K L₁).symm M).eval
  refine ⟨sec, ?_⟩
  apply B'_hom_ext K
  · intro i
    change ((points K L₁).symm M).eval (orbMap K (vB K i)) = ι (vB K i)
    rw [orbMap_vB, orbV_eval, MulEquiv.apply_symm_apply]
    rw [sympBasisOfPair_col1, sympBasisOfPair_col3]
    linear_combination w i * h2
  · intro i j hij
    change ((points K L₁).symm M).eval (orbMap K (pB K i j)) = ι (pB K i j)
    rw [orbMap_pB, orbP_eval, MulEquiv.apply_symm_apply, sympBasisOfPair_col1, sympBasisOfPair_col1,
      sympBasisOfPair_col3, sympBasisOfPair_col3]
    have hstep : (v i + w i) * w j + (v j + w j) * w i = v i * w j + v j * w i := by
      linear_combination w i * w j * h2
    rw [hstep]
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · simp only [v, w]; simp; linear_combination ι (pB K 0 1) * hv0i
    · simp only [v, w]; simp; linear_combination ι (pB K 0 2) * hv0i
    · simp only [v, w]; simp; linear_combination ι (pB K 0 3) * hv0i
    · simp only [v, w]; simp; linear_combination v0i * hc012 - ι (pB K 1 2) * hv0i - ι (pB K 1 2) * h2
    · simp only [v, w]; simp; linear_combination v0i * hc013 - ι (pB K 1 3) * hv0i - ι (pB K 1 3) * h2
    · simp only [v, w]; simp; linear_combination v0i * hc023 - ι (pB K 2 3) * hv0i - ι (pB K 2 3) * h2

private theorem exists_sec2 :
    ∃ sec : Coord K →ₐ[K] Localization.Away (f42 K),
      sec.comp (orbMap K) = IsScalarTower.toAlgHom K (B' K) (Localization.Away (f42 K)) := by
  let L₂ := Localization.Away (f42 K)
  let ι : B' K →ₐ[K] L₂ := IsScalarTower.toAlgHom K (B' K) L₂
  have h2 : (2 : L₂) = 0 := two_eq_zero_alg K
  have hprod : IsUnit (ι (vB K 3) * ι (pB K 1 2)) := by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (f42 K)
  obtain ⟨u3, hu3⟩ := isUnit_of_mul_isUnit_left hprod
  obtain ⟨up, hup⟩ := isUnit_of_mul_isUnit_right hprod
  let v3i : L₂ := (u3⁻¹ : L₂ˣ)
  let p12i : L₂ := (up⁻¹ : L₂ˣ)
  have hv3i : v3i * ι (vB K 3) = 1 := by rw [← hu3]; exact u3.inv_val
  have hp12i : p12i * ι (pB K 1 2) = 1 := by rw [← hup]; exact up.inv_val
  let v : Fin 4 → L₂ := fun i => ι (vB K i)
  let w : Fin 4 → L₂ := ![v3i * ι (pB K 0 3), v3i * ι (pB K 1 3), v3i * ι (pB K 2 3), 0]
  let c : Fin 4 → L₂ := ![0, 0, v3i, 0]
  let u : Fin 4 → L₂ := ![p12i * ι (vB K 2), 0, 0, p12i * ι (vB K 1)]
  have hlin : ι (pB K 0 1) + ι (pB K 2 3) = 0 := by rw [← map_add, pB_01_add_23, map_zero]
  have hc013 : ι (vB K 0) * ι (pB K 1 3) + ι (vB K 1) * ι (pB K 0 3) +
      ι (vB K 3) * ι (pB K 0 1) = 0 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, B'_cubic_013, map_zero]
  have hc023 : ι (vB K 0) * ι (pB K 2 3) + ι (vB K 2) * ι (pB K 0 3) +
      ι (vB K 3) * ι (pB K 0 2) = 0 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, B'_cubic_023, map_zero]
  have hc123 : ι (vB K 1) * ι (pB K 2 3) + ι (vB K 2) * ι (pB K 1 3) +
      ι (vB K 3) * ι (pB K 1 2) = 0 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, B'_cubic_123, map_zero]
  have hvw : sympForm v w = 0 := by
    simp only [sympForm, v, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination
      v3i * hc013 - ι (pB K 0 1) * hv3i - ι (pB K 2 3) * hv3i + hlin -
      v3i * ι (vB K 1) * ι (pB K 0 3) * h2 - (ι (pB K 0 1) + ι (pB K 2 3)) * h2
  have hcv : sympForm c v = 1 := by
    simp only [sympForm, c, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hv3i
  have hcw : sympForm c w = 0 := by
    simp only [sympForm, c, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have huw : sympForm u w = 1 := by
    simp only [sympForm, u, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination
      p12i * v3i * hc123 - p12i * ι (pB K 1 2) * hv3i - hp12i -
      p12i * v3i * ι (vB K 1) * ι (pB K 2 3) * h2 - h2
  let M : Mat L₂ := sympBasisOfPair K v w c u hvw hcv hcw huw
  let sec : Coord K →ₐ[K] L₂ := ((points K L₂).symm M).eval
  refine ⟨sec, ?_⟩
  apply B'_hom_ext K
  · intro i
    change ((points K L₂).symm M).eval (orbMap K (vB K i)) = ι (vB K i)
    rw [orbMap_vB, orbV_eval, MulEquiv.apply_symm_apply]
    rw [sympBasisOfPair_col1, sympBasisOfPair_col3]
    linear_combination w i * h2
  · intro i j hij
    change ((points K L₂).symm M).eval (orbMap K (pB K i j)) = ι (pB K i j)
    rw [orbMap_pB, orbP_eval, MulEquiv.apply_symm_apply, sympBasisOfPair_col1, sympBasisOfPair_col1,
      sympBasisOfPair_col3, sympBasisOfPair_col3]
    have hstep : (v i + w i) * w j + (v j + w j) * w i = v i * w j + v j * w i := by
      linear_combination w i * w j * h2
    rw [hstep]
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · simp only [v, w]; simp; linear_combination v3i * hc013 - ι (pB K 0 1) * hv3i - ι (pB K 0 1) * h2
    · simp only [v, w]; simp; linear_combination v3i * hc023 - ι (pB K 0 2) * hv3i - ι (pB K 0 2) * h2
    · simp only [v, w]; simp; linear_combination ι (pB K 0 3) * hv3i
    · simp only [v, w]; simp; linear_combination v3i * hc123 - ι (pB K 1 2) * hv3i - ι (pB K 1 2) * h2
    · simp only [v, w]; simp; linear_combination ι (pB K 1 3) * hv3i
    · simp only [v, w]; simp; linear_combination ι (pB K 2 3) * hv3i

/-- `orbMap : B' K →ₐ[K] Coord K` is injective over every char-2 field `K`. -/
theorem orbMap_injective : Function.Injective (orbMap K) := by
  obtain ⟨sec, hsec⟩ := exists_sec1 K
  intro x y hxy
  have h1 : algebraMap (B' K) (Localization.Away (f01 K)) x =
      algebraMap (B' K) (Localization.Away (f01 K)) y := by
    have hx := DFunLike.congr_fun hsec x
    have hy := DFunLike.congr_fun hsec y
    change sec (orbMap K x) = algebraMap (B' K) _ x at hx
    change sec (orbMap K y) = algebraMap (B' K) _ y at hy
    rw [← hx, ← hy, hxy]
  have hinj : Function.Injective (algebraMap (B' K) (Localization.Away (f01 K))) := by
    apply IsLocalization.injective (M := Submonoid.powers (f01 K))
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    exact f01_pow_cancel K n (by rw [mul_zero, mul_comm]; exact ha)
  exact hinj h1

private theorem clear_denom_of_sec [IsAlgClosed K] (f : B' K)
    (sec : Coord K →ₐ[K] Localization.Away f)
    (hsec : sec.comp (orbMap K) = IsScalarTower.toAlgHom K (B' K) (Localization.Away f))
    (r : Coord K)
    (hr : r ∈ ((group K).coneAction (reductive K).smooth).reducedRight
      (coneEval (X_lie K) (X_rsq K))) :
    ∃ (a : B' K) (m : ℕ), orbMap K (f ^ (m + 1)) * r = orbMap K (f * a) := by
  obtain ⟨⟨a, ⟨s, m, rfl⟩⟩, hloc⟩ := IsLocalization.surj (Submonoid.powers f) (sec r)
  dsimp only at hloc
  refine ⟨a, m, ?_⟩
  apply (group K).separating_of_smooth (reductive K).smooth
  intro g
  by_cases hgf : g.eval (orbMap K f) = 0
  · simp only [map_mul, map_pow, hgf]
    ring
  · let ev : B' K →ₐ[K] K := g.eval.comp (orbMap K)
    have hunit : IsUnit (ev f) := isUnit_iff_ne_zero.mpr hgf
    let liftRing : Localization.Away f →+* K := IsLocalization.Away.lift f hunit
    let lift : Localization.Away f →ₐ[K] K :=
      { liftRing with
        commutes' := fun c => by
          have hc : algebraMap K (Localization.Away f) c =
              algebraMap (B' K) (Localization.Away f) (algebraMap K (B' K) c) :=
            IsScalarTower.algebraMap_apply K (B' K) (Localization.Away f) c
          rw [hc]
          change IsLocalization.Away.lift f hunit (algebraMap (B' K) _ (algebraMap K (B' K) c)) = c
          rw [IsLocalization.Away.lift_eq]
          exact ev.commutes c }
    let g₁ : (group K).Point K := ⟨lift.comp sec⟩
    have hsame (b : B' K) : g₁.eval (orbMap K b) = g.eval (orbMap K b) := by
      change lift (sec (orbMap K b)) = g.eval (orbMap K b)
      have hb := DFunLike.congr_fun hsec b
      change sec (orbMap K b) = algebraMap (B' K) _ b at hb
      rw [hb]
      exact IsLocalization.Away.lift_eq f hunit b
    have hfix : FixesPair K (points K K (g₁⁻¹ * g)) := by
      rw [map_mul, map_inv]
      refine fixesPair_inv_mul K (fun i => ?_) (fun i j => ?_)
      · rw [← orbV_eval, ← orbV_eval, ← orbMap_vB, hsame]
      · rw [← orbP_eval, ← orbP_eval, ← orbMap_pB, hsame]
    have hstab : g₁⁻¹ * g ∈ ((group K).coneAction (reductive K).smooth).stabilizer
        (coneEval (X_lie K) (X_rsq K)) :=
      (mem_stabilizer_X_iff K (g₁⁻¹ * g)).mpr hfix
    have hrinv : r ∈ (group K).rightInvariants
        (((group K).coneAction (reductive K).smooth).stabilizer (coneEval (X_lie K) (X_rsq K))) := by
      rwa [((group K).coneAction (reductive K).smooth).reducedRight_eq
        (coneEval (X_lie K) (X_rsq K)) ((group K).separating_of_smooth (reductive K).smooth)] at hr
    have hgr : g.eval r = g₁.eval r := by
      have hfixr := (AffineGroup.mem_rightInvariants (group K) _ r).mp hrinv (g₁⁻¹ * g) hstab
      have hev := congrArg (fun x : Coord K => g₁.eval x) hfixr
      change (group K).regular ((group K).regularR (g₁⁻¹ * g) r) g₁ = g₁.eval r at hev
      rw [(group K).regular_right, mul_inv_cancel_left] at hev
      exact hev
    have hstep : g.eval (orbMap K (f ^ m) * r) = g.eval (orbMap K a) := by
      rw [map_mul, ← hsame (f ^ m), hgr, ← map_mul]
      change lift (sec (orbMap K (f ^ m) * r)) = g.eval (orbMap K a)
      rw [map_mul, mul_comm]
      have hfm := DFunLike.congr_fun hsec (f ^ m)
      change sec (orbMap K (f ^ m)) = algebraMap (B' K) _ (f ^ m) at hfm
      rw [hfm, hloc]
      exact IsLocalization.Away.lift_eq f hunit a
    rw [pow_succ, map_mul, map_mul, map_mul, mul_right_comm, ← map_mul g.eval, hstep, map_mul,
      map_mul]
    ring

theorem orbMapR_surjective [IsAlgClosed K] : Function.Surjective (orbMapR K) := by
  intro ⟨r, hr⟩
  obtain ⟨sec₁, hsec₁⟩ := exists_sec1 K
  obtain ⟨sec₂, hsec₂⟩ := exists_sec2 K
  obtain ⟨a₁, m, h1⟩ := clear_denom_of_sec K (f01 K) sec₁ hsec₁ r hr
  obtain ⟨a₂, k, h2⟩ := clear_denom_of_sec K (f42 K) sec₂ hsec₂ r hr
  have hcross : orbMap K (f42 K ^ (k + 1) * (f01 K * a₁)) =
      orbMap K (f01 K ^ (m + 1) * (f42 K * a₂)) := by
    rw [map_mul (orbMap K) (f42 K ^ (k + 1)), map_mul (orbMap K) (f01 K ^ (m + 1)), ← h1, ← h2]
    ring
  obtain ⟨b, hb⟩ := B'_coprime_dvd K (orbMap_injective K hcross)
  refine ⟨b, Subtype.ext ?_⟩
  have hmul : orbMap K (f01 K ^ (m + 1)) * (r - orbMap K b) = 0 := by
    rw [mul_sub, h1, hb, map_mul, sub_self]
  have hne : orbMap K (f01 K ^ (m + 1)) ≠ 0 := by
    intro hz
    have h0 : f01 K ^ (m + 1) = 0 := orbMap_injective K (hz.trans (map_zero _).symm)
    have h10 : (1 : B' K) = 0 := f01_pow_cancel K (m + 1) (by rw [mul_one, mul_zero]; exact h0)
    have hnf := congrArg (fun x => basisEquiv K x (0, ⟨0, fun _ => Or.inl rfl⟩)) h10
    have hone : basisElem K (0, ⟨0, fun _ => Or.inl rfl⟩) = 1 := by
      rw [basisElem_eq, MvPolynomial.monomial_zero', bMonPent, MvPolynomial.monomial_zero']
      simp only [map_one, mul_one]
    rw [← hone, basisEquiv_basisElem, ite_eq_left rfl, map_zero, Finsupp.zero_apply] at hnf
    exact one_ne_zero hnf
  have : IsDomain (Coord K) := (reductive K).domain
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)).symm

/-- Over `[IsAlgClosed K]`, `orbMap` identifies `B' K` isomorphically with the
orbit invariant ring `R_X = k[Sp₄]^{J_X}`. -/
def orbEquivR [IsAlgClosed K] :
    B' K ≃ₐ[K]
      ((group K).coneAction (reductive K).smooth).reducedRight
        (coneEval (X_lie K) (X_rsq K)) :=
  AlgEquiv.ofBijective (orbMapR K)
    ⟨fun _ _ h => orbMap_injective K (congrArg Subtype.val h), orbMapR_surjective K⟩

end
end CharTwo.Sp4
