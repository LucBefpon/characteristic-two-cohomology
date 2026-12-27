import CharTwo.ExampleSp4Iso

/-!
# Post-proof bigrading remark for `Sp₄` (`degrees.tex`, lines 575–587)

Over an algebraically closed field `K` of characteristic two, we formalize every
statement of the post-proof bigrading remark following Proposition 10.9 (`prop:spfour`):
1. The opposite Borel `(oppFlag K).minus` is precisely the stabilizer of the isotropic
   flag `k v_* ⊂ L` (`v_* = f₁ + f₂`, `L = ⟨f₁, f₂⟩`), and `J_X = (oppFlag K).Uminus`
   is its unipotent radical.
2. Right translation by the torus `(oppFlag K).T` scales the `v_i` coordinates by
   `-ω₁` and the `p_{ij}` coordinates by `-ω₂` (so `f(g t⁻¹) = ω₁(t) f(g)` on `v_i`
   and `f(g t⁻¹) = ω₂(t) f(g)` on `p_{ij}`), matching the induction convention of
   `(oppData K).nabla`.
3. In the untwisted cohomology algebra `Untwist K (group K).H` (identified with `B' K`
   via `presentationUntwistH`), the `(a, b)`-bidegree piece `untwistBidegPiece K a b`
   is canonically and `Sp₄(K)`-equivariantly isomorphic to
   `(oppData K).nabla (a • ω₁ + b • ω₂)`, of highest-weight height `3a + 4b` and
   cohomological degree `a + 2b`.
4. In cohomological degree 2:
   - `Untwist.sub ((group K).Hq 2) = untwistBidegPiece K 2 0 ⊔ untwistBidegPiece K 0 1`
     (disjoint),
   - `untwistBidegPiece K 2 0 ≃ₗ[K] (oppData K).nabla (2 • ω₁)` has height `6`,
     dimension `10`, and is spanned by the ten products `v_i v_j`,
   - `untwistBidegPiece K 0 1 ≃ₗ[K] (oppData K).nabla ω₂` has height `4`,
     dimension `5`, and is spanned by the five independent `p_{ij}`,
   - total degree-2 dimension `10 + 5 = 15 = finrank (Hq 2) = finrank (FirstExtq 2)`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup CharTwo.Lattice

variable (K : Type) [Field K] [CharP K 2]

/-! ## The flag stabilizer `(oppFlag K).minus` and right torus translation laws -/

section FlagAndTorus

/-- `g ∈ Sp₄(K)` stabilizes the flag `k v_* ⊂ L = ⟨f₁, f₂⟩` (`v_* = f₁ + f₂`). -/
def StabilizesFlag (g : Mat K) : Prop :=
  (∃ α : K, ∀ i : Fin 4, g.val i 1 + g.val i 3 = if i = 1 ∨ i = 3 then α else 0) ∧
  (g.val 0 1 = 0 ∧ g.val 2 1 = 0 ∧ g.val 0 3 = 0 ∧ g.val 2 3 = 0)

theorem mem_oppFlag_minus_iff [Infinite K] (g : (group K).Point K) :
    g ∈ (oppFlag K).minus ↔ StabilizesFlag K (points K K g) := by
  have hconj : ∀ x : (group K).Point K,
      points K K ((h0Iso K).inv.point x) = h0Mat K * points K K x * h0Mat K := by
    intro x
    change points K K ((conjugate (h0Pt K)⁻¹).point x) = _
    rw [conjugate_point, map_mul, map_mul, map_inv, h0Pt_inv]
    have hb : points K K (base K (h0Pt K)) = h0Mat K := MulEquiv.apply_symm_apply _ _
    rw [hb, h0Mat_inv]
  have hiff : g ∈ (oppFlag K).minus ↔ (h0Iso K).inv.point g ∈ lowerSubgroup K := by
    have h := (h0Iso K).move_minus (stdFlag K) ((h0Iso K).inv.point g)
    rw [(h0Iso K).hom_point] at h
    exact h
  rw [hiff]
  let M : Mat K := points K K g
  let H : Mat K := h0Mat K * M * h0Mat K
  have hH_eq : points K K ((h0Iso K).inv.point g) = H := hconj g
  have hH_col1 (i : Fin 4) :
      H.val i 1 = (h0Mat K * M).val i 1 + (h0Mat K * M).val i 3 := by
    change (h0Mat K * M * h0Mat K).val i 1 = _
    rw [Mat.mul_apply]; simp [h0Mat]
  have hH_col3 (i : Fin 4) : H.val i 3 = (h0Mat K * M).val i 3 := by
    change (h0Mat K * M * h0Mat K).val i 3 = _
    rw [Mat.mul_apply]; simp [h0Mat]
  have hh0M (i j : Fin 4) :
      (h0Mat K * M).val i j =
        match i with
        | 0 => M.val 0 j + M.val 2 j
        | 1 => M.val 1 j
        | 2 => M.val 2 j
        | 3 => M.val 1 j + M.val 3 j := by
    rw [Mat.mul_apply]; fin_cases i <;> simp [h0Mat]
  change (h0Iso K).inv.point g ∈ lowerSubgroup K ↔ StabilizesFlag K M
  constructor
  · intro hlow
    have hz : ∀ i j : Fin 4, ord i < ord j → H.val i j = 0 := by
      intro i j hij; rw [← hH_eq]; exact hlow i j hij
    have h01 : H.val 0 1 = 0 := hz 0 1 (by decide)
    have h21 : H.val 2 1 = 0 := hz 2 1 (by decide)
    have h31 : H.val 3 1 = 0 := hz 3 1 (by decide)
    have h03 : H.val 0 3 = 0 := hz 0 3 (by decide)
    have h23 : H.val 2 3 = 0 := hz 2 3 (by decide)
    have hM23 : M.val 2 3 = 0 := by
      have h := h23; rw [hH_col3, hh0M] at h; exact h
    have hM03 : M.val 0 3 = 0 := by
      have h := h03; rw [hH_col3, hh0M, hM23, add_zero] at h; exact h
    have hM21 : M.val 2 1 = 0 := by
      have h := h21; rw [hH_col1, hh0M, hh0M, hM23, add_zero] at h; exact h
    have hM01 : M.val 0 1 = 0 := by
      have h := h01; rw [hH_col1, hh0M, hh0M, hM21, hM03, hM23] at h
      simpa using h
    have h13 : M.val 1 1 + M.val 1 3 = M.val 3 1 + M.val 3 3 := by
      have h := h31; rw [hH_col1, hh0M, hh0M] at h
      have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
      linear_combination h - (M.val 3 1 + M.val 3 3) * h2
    refine ⟨⟨M.val 1 1 + M.val 1 3, fun i => ?_⟩, hM01, hM21, hM03, hM23⟩
    fin_cases i
    · simp [hM01, hM03]
    · simp
    · simp [hM21, hM23]
    · simpa using h13.symm
  · rintro ⟨⟨α, hα⟩, hM01, hM21, hM03, hM23⟩
    have hα1 : M.val 1 1 + M.val 1 3 = α := by simpa using hα 1
    have hα3 : M.val 3 1 + M.val 3 3 = α := by simpa using hα 3
    have hH01 : H.val 0 1 = 0 := by rw [hH_col1, hh0M, hh0M, hM01, hM21, hM03, hM23]; simp
    have hH21 : H.val 2 1 = 0 := by rw [hH_col1, hh0M, hh0M, hM21, hM23]; simp
    have hH31 : H.val 3 1 = 0 := by
      rw [hH_col1, hh0M, hh0M]
      have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
      linear_combination hα1 + hα3 + α * h2
    have hH03 : H.val 0 3 = 0 := by rw [hH_col3, hh0M, hM03, hM23]; simp
    have hH23 : H.val 2 3 = 0 := by rw [hH_col3, hh0M, hM23]
    have hH11_ne : H.val 1 1 ≠ 0 := by
      intro h11
      have hsym := congrArg (fun N : Matrix (Fin 4) (Fin 4) K => N 0 1) H.prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J,
        hH01, h11, hH21, hH31] at hsym
      simp at hsym
    have hH02 : H.val 0 2 = 0 := by
      have hsym := congrArg (fun N : Matrix (Fin 4) (Fin 4) K => N 2 1) H.prop
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J,
        hH01, hH21, hH31] at hsym
      have hmul : H.val 0 2 * H.val 1 1 = 0 := by simpa using hsym
      exact (mul_eq_zero.mp hmul).resolve_right hH11_ne
    intro i j hij
    rw [hH_eq]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hH01 | exact hH02 | exact hH03 |
              exact hH21 | exact hH23 | exact hH31

theorem oppTorus_apply [Infinite K] (t : TorusPoints K 2) :
    points K K ((oppFlag K).T.τ t) = h0Mat K * diagMat K t * h0Mat K := by
  have h1 : (oppFlag K).T.τ t = (h0Iso K).hom.point ((stdTorus K).τ t) :=
    (h0Iso K).move_τ (stdFlag K) t
  rw [h1]
  change points K K ((conjugate (h0Pt K)).point ((stdTorus K).τ t)) = _
  rw [conjugate_point, map_mul, map_mul, map_inv]
  have hb : points K K (base K (h0Pt K)) = h0Mat K := MulEquiv.apply_symm_apply _ _
  have hd : points K K ((stdTorus K).τ t) = diagMat K t := MulEquiv.apply_symm_apply _ _
  rw [hb, h0Mat_inv, hd]

theorem oppTorus_inv_apply [Infinite K] (t : TorusPoints K 2) :
    points K K (((oppFlag K).T.τ t)⁻¹) = h0Mat K * diagMat K t⁻¹ * h0Mat K := by
  rw [← map_inv, oppTorus_apply]

private theorem oppTorus_inv_cols [Infinite K] (t : TorusPoints K 2) :
    let T := h0Mat K * diagMat K t⁻¹ * h0Mat K
    T.val 0 1 = 0 ∧ T.val 1 1 = (t 0 : K) ∧ T.val 2 1 = 0 ∧
    T.val 3 1 = (t 0 : K) + (t 1 : K) ∧
    T.val 0 3 = 0 ∧ T.val 1 3 = 0 ∧ T.val 2 3 = 0 ∧ T.val 3 3 = (t 1 : K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Mat.mul_apply, h0Mat, diagMat_apply]

omit [CharP K 2] in
private theorem mat_mul_entry (A B : Mat K) (i j : Fin 4) :
    (A * B).val i j =
      A.val i 0 * B.val 0 j + A.val i 1 * B.val 1 j +
      A.val i 2 * B.val 2 j + A.val i 3 * B.val 3 j :=
  Mat.mul_apply A B i j

theorem orbV_eval_right_oppTorus [Infinite K] (g : (group K).Point K)
    (t : TorusPoints K 2) (i : Fin 4) :
    (g * ((oppFlag K).T.τ t)⁻¹).eval (orbV K i) =
      (character ω₁ t : K) * g.eval (orbV K i) := by
  rw [orbV_eval, orbV_eval, map_mul, oppTorus_inv_apply]
  obtain ⟨h01, h11, h21, h31, h03, h13, h23, h33⟩ := oppTorus_inv_cols K t
  rw [mat_mul_entry K (points K K g), mat_mul_entry K (points K K g),
    h01, h11, h21, h31, h03, h13, h23, h33]
  have hchar : (character ω₁ t : K) = (t 0 : K) := by
    simp [character, Fin.prod_univ_two, ω₁]
  rw [hchar]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination (points K K g).val i 3 * (t 1 : K) * h2

theorem orbP_eval_right_oppTorus [Infinite K] (g : (group K).Point K)
    (t : TorusPoints K 2) (i j : Fin 4) :
    (g * ((oppFlag K).T.τ t)⁻¹).eval (orbP K i j) =
      (character ω₂ t : K) * g.eval (orbP K i j) := by
  rw [orbP_eval, orbP_eval, map_mul, oppTorus_inv_apply]
  obtain ⟨h01, h11, h21, h31, h03, h13, h23, h33⟩ := oppTorus_inv_cols K t
  rw [mat_mul_entry K (points K K g), mat_mul_entry K (points K K g),
    mat_mul_entry K (points K K g), mat_mul_entry K (points K K g),
    h01, h11, h21, h31, h03, h13, h23, h33]
  have hchar : (character ω₂ t : K) = (t 0 : K) * (t 1 : K) := by
    simp [character, Fin.prod_univ_two, ω₂]
  rw [hchar]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination
    (points K K g).val i 3 * (points K K g).val j 3 * ((t 0 : K) + (t 1 : K)) * (t 1 : K) * h2

theorem orbV_eval_right_oppTorus_pos [Infinite K] (g : (group K).Point K)
    (t : TorusPoints K 2) (i : Fin 4) :
    (g * (oppFlag K).T.τ t).eval (orbV K i) =
      (character (-ω₁) t : K) * g.eval (orbV K i) := by
  have h := orbV_eval_right_oppTorus K g t⁻¹ i
  rw [map_inv, inv_inv, character_inv, ← character_neg] at h
  exact h

theorem orbP_eval_right_oppTorus_pos [Infinite K] (g : (group K).Point K)
    (t : TorusPoints K 2) (i j : Fin 4) :
    (g * (oppFlag K).T.τ t).eval (orbP K i j) =
      (character (-ω₂) t : K) * g.eval (orbP K i j) := by
  have h := orbP_eval_right_oppTorus K g t⁻¹ i j
  rw [map_inv, inv_inv, character_inv, ← character_neg] at h
  exact h

omit [CharP K 2] in
private theorem character_comb (a b : ℕ) (t : TorusPoints K 2) :
    (character (a • ω₁ + b • ω₂) t : K) =
      (character ω₁ t : K) ^ a * (character ω₂ t : K) ^ b := by
  have h0 : (a • ω₁ + b • ω₂) 0 = (a : ℤ) + (b : ℤ) := by
    change a • ω₁ 0 + b • ω₂ 0 = _; simp [ω₁, ω₂]
  have h1 : (a • ω₁ + b • ω₂) 1 = (b : ℤ) := by
    change a • ω₁ 1 + b • ω₂ 1 = _; simp [ω₁, ω₂]
  have hc1 : (character ω₁ t : K) = (t 0 : K) := by
    simp [character, Fin.prod_univ_two, ω₁]
  have hc2 : (character ω₂ t : K) = (t 0 : K) * (t 1 : K) := by
    simp [character, Fin.prod_univ_two, ω₂]
  rw [hc1, hc2, character, Fin.prod_univ_two, h0, h1, zpow_add, zpow_natCast, zpow_natCast,
    zpow_natCast, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_pow]
  ring

private theorem orbMap_basisElem_right_oppTorus [Infinite K] (p : BIdx)
    (g : (group K).Point K) (t : TorusPoints K 2) :
    (g * ((oppFlag K).T.τ t)⁻¹).eval (orbMap K (basisElem K p)) =
      (character (idxA p • ω₁ + idxB p • ω₂) t : K) * g.eval (orbMap K (basisElem K p)) := by
  have hfin4 : p.1 = Finsupp.single 0 (p.1 0) + Finsupp.single 1 (p.1 1) +
      Finsupp.single 2 (p.1 2) + Finsupp.single 3 (p.1 3) := by
    ext i; fin_cases i <;> simp
  have hz5_single (a b : ZMod 5) (n : ℕ) :
      Finsupp.single a n b = if a.val = b.val then n else 0 := by
    rw [Finsupp.single_apply]
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left (congrArg ZMod.val h)]
    · rw [ite_eq_right h, ite_eq_right (fun hv => h (ZMod.val_injective 5 hv))]
  have hz5 : p.2.val = Finsupp.single (0 : ZMod 5) (p.2.val 0) +
      Finsupp.single (1 : ZMod 5) (p.2.val 1) + Finsupp.single (2 : ZMod 5) (p.2.val 2) +
      Finsupp.single (3 : ZMod 5) (p.2.val 3) + Finsupp.single (4 : ZMod 5) (p.2.val 4) := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      match i with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
      | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have h1 : (1 : ZMod 5).val = 1 := rfl
    have h2 : (2 : ZMod 5).val = 2 := rfl
    have h3 : (3 : ZMod 5).val = 3 := rfl
    have h4 : (4 : ZMod 5).val = 4 := rfl
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp [Finsupp.add_apply, hz5_single, h1, h2, h3, h4]
  have hsmon : (MvPolynomial.monomial p.1 (1 : K) : SPoly K) =
      MvPolynomial.X 0 ^ p.1 0 * MvPolynomial.X 1 ^ p.1 1 *
      MvPolynomial.X 2 ^ p.1 2 * MvPolynomial.X 3 ^ p.1 3 := by
    have hX (i : Fin 4) (n : ℕ) :
        (MvPolynomial.X i : SPoly K) ^ n = MvPolynomial.monomial (Finsupp.single i n) 1 :=
      MvPolynomial.X_pow_eq_monomial
    rw [hX, hX, hX, hX, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_one, mul_one]
    exact congrArg (fun d => MvPolynomial.monomial d (1 : K)) hfin4
  have hbmon : (MvPolynomial.monomial p.2.val (1 : SPoly K) : PentPoly K) =
      MvPolynomial.X (0 : ZMod 5) ^ p.2.val 0 * MvPolynomial.X (1 : ZMod 5) ^ p.2.val 1 *
      MvPolynomial.X (2 : ZMod 5) ^ p.2.val 2 * MvPolynomial.X (3 : ZMod 5) ^ p.2.val 3 *
      MvPolynomial.X (4 : ZMod 5) ^ p.2.val 4 := by
    have hX (i : ZMod 5) (n : ℕ) :
        (MvPolynomial.X i : PentPoly K) ^ n = MvPolynomial.monomial (Finsupp.single i n) 1 :=
      MvPolynomial.X_pow_eq_monomial
    rw [hX, hX, hX, hX, hX, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      mul_one, mul_one, mul_one, mul_one]
    exact congrArg (fun m => MvPolynomial.monomial m (1 : SPoly K)) hz5
  have hbe : basisElem K p =
      (vB K 0 ^ p.1 0 * pB K 0 1 ^ p.1 1 * pB K 1 2 ^ p.1 2 * vB K 3 ^ p.1 3) *
      (pB K 0 3 ^ p.2.val 0 * vB K 1 ^ p.2.val 1 * pB K 0 2 ^ p.2.val 2 *
       pB K 1 3 ^ p.2.val 3 * vB K 2 ^ p.2.val 4) := by
    rw [basisElem_eq, hsmon, bMonPent, hbmon]
    simp only [map_mul, map_pow]
    have hs0 : sPolyToB' K (MvPolynomial.X 0) = vB K 0 := MvPolynomial.aeval_X _ 0
    have hs1 : sPolyToB' K (MvPolynomial.X 1) = pB K 0 1 := MvPolynomial.aeval_X _ 1
    have hs2 : sPolyToB' K (MvPolynomial.X 2) = pB K 1 2 := MvPolynomial.aeval_X _ 2
    have hs3 : sPolyToB' K (MvPolynomial.X 3) = vB K 3 := MvPolynomial.aeval_X _ 3
    have hb0 : ofPent K (pentMk K (MvPolynomial.X (0 : ZMod 5))) = pB K 0 3 :=
      MvPolynomial.eval₂Hom_X' _ _ 0
    have hb1 : ofPent K (pentMk K (MvPolynomial.X (1 : ZMod 5))) = vB K 1 :=
      MvPolynomial.eval₂Hom_X' _ _ 1
    have hb2 : ofPent K (pentMk K (MvPolynomial.X (2 : ZMod 5))) = pB K 0 2 :=
      MvPolynomial.eval₂Hom_X' _ _ 2
    have hb3 : ofPent K (pentMk K (MvPolynomial.X (3 : ZMod 5))) = pB K 1 3 :=
      MvPolynomial.eval₂Hom_X' _ _ 3
    have hb4 : ofPent K (pentMk K (MvPolynomial.X (4 : ZMod 5))) = vB K 2 :=
      MvPolynomial.eval₂Hom_X' _ _ 4
    rw [hs0, hs1, hs2, hs3, hb0, hb1, hb2, hb3, hb4]
  rw [hbe]
  have hv (i : Fin 4) := orbV_eval_right_oppTorus K g t i
  have hp (i j : Fin 4) := orbP_eval_right_oppTorus K g t i j
  simp only [map_mul, map_pow, orbMap_vB, orbMap_pB]
  rw [hv 0, hv 1, hv 2, hv 3, hp 0 1, hp 1 2, hp 0 3, hp 0 2, hp 1 3]
  simp only [mul_pow, character_comb, idxA, idxB, sDegA, sDegB, bDegA, bDegB, pow_add]
  ring

theorem orbMap_bideg_right_oppTorus [Infinite K] {a b : ℕ} {x : B' K}
    (hx : x ∈ bidegPiece K a b) (g : (group K).Point K) (t : TorusPoints K 2) :
    (g * ((oppFlag K).T.τ t)⁻¹).eval (orbMap K x) =
      (character (a • ω₁ + b • ω₂) t : K) * g.eval (orbMap K x) := by
  conv_lhs => rw [basis_expansion K x]
  conv_rhs => rw [basis_expansion K x]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hab := (mem_bidegPiece_iff_basisEquiv K a b x).mp hx p hp
  simp only [map_smul, smul_eq_mul]
  rw [orbMap_basisElem_right_oppTorus, hab.1, hab.2]
  ring

end FlagAndTorus

/-! ## Identification of `(a, b)`-bidegree pieces with `(oppData K).nabla (a • ω₁ + b • ω₂)` -/

section BigradingNabla
variable [IsAlgClosed K]

omit [CharP K 2] in
private theorem linear_indep_characters {S : Finset (Lattice 2)} {c : Lattice 2 → K}
    (h : ∀ t : TorusPoints K 2, ∑ m ∈ S, c m * (character m t : K) = 0) :
    ∀ m ∈ S, c m = 0 := by
  classical
  induction S using Finset.induction generalizing c with
  | empty => intro m hm; exact absurd hm (Finset.notMem_empty _)
  | @insert m₀ S' hm₀ ih =>
    have hS' : ∀ m ∈ S', c m = 0 := by
      have hdiff (s : TorusPoints K 2) (t : TorusPoints K 2) :
          ∑ m ∈ S', (c m * ((character m s : K) - (character m₀ s : K))) * (character m t : K) =
            0 := by
        have h1 := h (s * t)
        have h2 := h t
        rw [Finset.sum_insert hm₀] at h1 h2
        have h3 :
            (c m₀ * (character m₀ (s * t) : K) + ∑ m ∈ S', c m * (character m (s * t) : K)) -
            (character m₀ s : K) *
              (c m₀ * (character m₀ t : K) + ∑ m ∈ S', c m * (character m t : K)) = 0 := by
          rw [h1, h2, mul_zero, sub_zero]
        rw [mul_add, Finset.mul_sum] at h3
        have hterm0 : c m₀ * (character m₀ (s * t) : K) =
            (character m₀ s : K) * (c m₀ * (character m₀ t : K)) := by
          rw [character_mul, Units.val_mul]; ring
        have hsum :
            (∑ m ∈ S', c m * (character m (s * t) : K)) -
            ∑ m ∈ S', (character m₀ s : K) * (c m * (character m t : K)) =
            ∑ m ∈ S', (c m * ((character m s : K) - (character m₀ s : K))) * (character m t : K) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [character_mul, Units.val_mul]; ring
        linear_combination h3 - hterm0 - hsum
      intro m hm
      have hne : m ≠ m₀ := fun he => hm₀ (he ▸ hm)
      obtain ⟨s, hs⟩ := Lattice.separate (K := K) hne
      have hprod : c m * ((character m s : K) - (character m₀ s : K)) = 0 :=
        ih (hdiff s) m hm
      have hsub_ne : (character m s : K) - (character m₀ s : K) ≠ 0 := by
        intro h0
        exact hs (Units.ext (sub_eq_zero.mp h0))
      exact (mul_eq_zero.mp hprod).resolve_right hsub_ne
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · have h1 := h 1
      rw [Finset.sum_insert hm₀, Finset.sum_eq_zero (fun k hk => by rw [hS' k hk, zero_mul]),
        add_zero, character_one, Units.val_one, mul_one] at h1
      exact h1
    · exact hS' m hm'

private theorem weight_comb_injective :
    Function.Injective (fun pq : ℕ × ℕ => pq.1 • ω₁ + pq.2 • ω₂) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h0 : (a₁ : ℤ) + (b₁ : ℤ) = (a₂ : ℤ) + (b₂ : ℤ) := by
    have := congrFun h 0
    change a₁ • ω₁ 0 + b₁ • ω₂ 0 = a₂ • ω₁ 0 + b₂ • ω₂ 0 at this
    simpa [ω₁, ω₂] using this
  have h1 : (b₁ : ℤ) = (b₂ : ℤ) := by
    have := congrFun h 1
    change a₁ • ω₁ 1 + b₁ • ω₂ 1 = a₂ • ω₁ 1 + b₂ • ω₂ 1 at this
    simpa [ω₁, ω₂] using this
  have hb : b₁ = b₂ := Int.ofNat.inj h1
  subst hb
  have ha : a₁ = a₂ := by omega
  rw [ha]

private theorem oppFlag_Uminus_inv {u : (group K).Point K} (hu : u ∈ (oppFlag K).Uminus) :
    u⁻¹ ∈ (oppFlag K).Uminus := by
  have hu' : u ∈ ((group K).coneAction (reductive K).smooth).stabilizer
      (coneEval (X_lie K) (X_rsq K)) := by
    rw [← SetLike.mem_coe, stabilizer_X_eq_oppFlag_Uminus]; exact hu
  have hinv : u⁻¹ ∈ ((group K).coneAction (reductive K).smooth).stabilizer
      (coneEval (X_lie K) (X_rsq K)) := Subgroup.inv_mem _ hu'
  rw [← stabilizer_X_eq_oppFlag_Uminus]; exact hinv

theorem regular_orbMap_mem_nabla {a b : ℕ} {x : B' K} (hx : x ∈ bidegPiece K a b) :
    (group K).regular (orbMap K x) ∈ (oppData K).nabla (a • ω₁ + b • ω₂) := by
  refine ⟨⟨orbMap K x, rfl⟩, fun g u hu => ?_, fun g τ hτ => ?_⟩
  · change (g * u⁻¹).eval (orbMap K x) = g.eval (orbMap K x)
    have hfix : FixesPair K (points K K u⁻¹) :=
      (mem_oppFlag_Uminus_iff K u⁻¹).mp (oppFlag_Uminus_inv K hu)
    obtain ⟨c, d, e, f, hmat⟩ := (fixesPair_iff_stabMat K _).mp hfix
    have hu_eq : u⁻¹ = (points K K).symm (stabMat K c d e f) := by
      rw [← hmat, MulEquiv.symm_apply_apply]
    rw [hu_eq]
    exact orbMap_right_fixed_stab K g c d e f x
  · obtain ⟨t, rfl⟩ := hτ
    change (g * ((oppFlag K).T.τ t)⁻¹).eval (orbMap K x) =
      (oppFlag K).T.χ (a • ω₁ + b • ω₂) ((oppFlag K).T.τ t) * g.eval (orbMap K x)
    rw [Torus.χ_apply]
    exact orbMap_bideg_right_oppTorus K hx g t

omit [IsAlgClosed K] in
private theorem sum_bidegProj_eq (x : B' K) :
    ∑ pq ∈ (basisEquiv K x).support.image (fun p => (idxA p, idxB p)),
      bidegProj K pq.1 pq.2 x = x := by
  classical
  apply (basisEquiv K).injective
  apply Finsupp.ext; intro p
  rw [map_sum]
  have hsum_apply (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → BIdx →₀ K) :
      (∑ pq ∈ S, f pq) p = ∑ pq ∈ S, f pq p := by
    induction S using Finset.induction with
    | empty => simp
    | insert y t hy ih => rw [Finset.sum_insert hy, Finset.sum_insert hy, Finsupp.add_apply, ih]
  rw [hsum_apply]
  simp_rw [bidegProj_basisEquiv]
  by_cases hp : p ∈ (basisEquiv K x).support
  · have himg : (idxA p, idxB p) ∈ (basisEquiv K x).support.image (fun q => (idxA q, idxB q)) :=
      Finset.mem_image_of_mem _ hp
    rw [Finset.sum_eq_single (idxA p, idxB p)]
    · simp
    · intro pq _ hne
      rw [ite_eq_right (fun h => hne (Prod.ext h.1.symm h.2.symm))]
    · intro h; exact absurd himg h
  · rw [Finsupp.notMem_support_iff.mp hp]
    refine Finset.sum_eq_zero fun pq _ => ?_
    simp

theorem regular_orbMap_mem_nabla_iff (a b : ℕ) (x : B' K) :
    (group K).regular (orbMap K x) ∈ (oppData K).nabla (a • ω₁ + b • ω₂) ↔
      x ∈ bidegPiece K a b := by
  classical
  constructor
  · intro hf
    let S : Finset (ℕ × ℕ) := (basisEquiv K x).support.image (fun p => (idxA p, idxB p))
    let S' : Finset (ℕ × ℕ) := insert (a, b) S
    have hsum_x : ∑ pq ∈ S, bidegProj K pq.1 pq.2 x = x := sum_bidegProj_eq K x
    have hmem_proj (pq : ℕ × ℕ) : bidegProj K pq.1 pq.2 x ∈ bidegPiece K pq.1 pq.2 := by
      rw [mem_bidegPiece_iff_basisEquiv]
      intro p hp
      have hne : basisEquiv K (bidegProj K pq.1 pq.2 x) p ≠ 0 := Finsupp.mem_support_iff.mp hp
      rw [bidegProj_basisEquiv] at hne
      by_contra hnot
      rw [ite_eq_right hnot] at hne
      exact hne rfl
    have hcoeff_zero (g : (group K).Point K) :
        g.eval (orbMap K (bidegProj K a b x - x)) = 0 := by
      let c : ℕ × ℕ → K := fun pq =>
        if pq = (a, b) then
          (if (a, b) ∈ S then g.eval (orbMap K (bidegProj K a b x)) else 0) -
            g.eval (orbMap K x)
        else g.eval (orbMap K (bidegProj K pq.1 pq.2 x))
      have heval (t : TorusPoints K 2) :
          ∑ pq ∈ S', c pq * (character (pq.1 • ω₁ + pq.2 • ω₂) t : K) = 0 := by
        have h1 : (g * ((oppFlag K).T.τ t)⁻¹).eval (orbMap K x) =
            (character (a • ω₁ + b • ω₂) t : K) * g.eval (orbMap K x) := by
          have hlaw := hf.2.2 g ((oppFlag K).T.τ t) ⟨t, rfl⟩
          change (g * ((oppFlag K).T.τ t)⁻¹).eval (orbMap K x) =
            (oppFlag K).T.χ (a • ω₁ + b • ω₂) ((oppFlag K).T.τ t) * g.eval (orbMap K x) at hlaw
          rwa [Torus.χ_apply] at hlaw
        have h2 : (g * ((oppFlag K).T.τ t)⁻¹).eval (orbMap K x) =
            ∑ pq ∈ S, g.eval (orbMap K (bidegProj K pq.1 pq.2 x)) *
              (character (pq.1 • ω₁ + pq.2 • ω₂) t : K) := by
          conv_lhs => rw [← hsum_x]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun pq _ => ?_
          rw [orbMap_bideg_right_oppTorus K (hmem_proj pq) g t, mul_comm]
        by_cases hab : (a, b) ∈ S
        · have hS'eq : S' = S := Finset.insert_eq_of_mem hab
          rw [hS'eq]
          have hsplit :
              ∑ pq ∈ S, c pq * (character (pq.1 • ω₁ + pq.2 • ω₂) t : K) =
              (∑ pq ∈ S, g.eval (orbMap K (bidegProj K pq.1 pq.2 x)) *
                (character (pq.1 • ω₁ + pq.2 • ω₂) t : K)) -
              g.eval (orbMap K x) * (character (a • ω₁ + b • ω₂) t : K) := by
            rw [← Finset.add_sum_erase S _ hab, ← Finset.add_sum_erase S _ hab]
            have hrest :
                ∑ pq ∈ S.erase (a, b), c pq * (character (pq.1 • ω₁ + pq.2 • ω₂) t : K) =
                ∑ pq ∈ S.erase (a, b), g.eval (orbMap K (bidegProj K pq.1 pq.2 x)) *
                  (character (pq.1 • ω₁ + pq.2 • ω₂) t : K) := by
              refine Finset.sum_congr rfl fun pq hpq => ?_
              have hne : pq ≠ (a, b) := (Finset.mem_erase.mp hpq).1
              simp [c, hne]
            rw [hrest]
            simp only [c, ite_true, ite_eq_left hab]
            ring
          rw [hsplit, ← h2, h1]; ring
        · rw [Finset.sum_insert hab]
          have hrest :
              ∑ pq ∈ S, c pq * (character (pq.1 • ω₁ + pq.2 • ω₂) t : K) =
              ∑ pq ∈ S, g.eval (orbMap K (bidegProj K pq.1 pq.2 x)) *
                (character (pq.1 • ω₁ + pq.2 • ω₂) t : K) := by
            refine Finset.sum_congr rfl fun pq hpq => ?_
            have hne : pq ≠ (a, b) := fun he => hab (he ▸ hpq)
            simp [c, hne]
          have hcab : c (a, b) = -g.eval (orbMap K x) := by
            simp only [c, ite_true, ite_eq_right hab, zero_sub]
          rw [hrest, ← h2, h1, hcab]
          ring
      let w : ℕ × ℕ → Lattice 2 := fun pq => pq.1 • ω₁ + pq.2 • ω₂
      let cW : Lattice 2 → K := fun m =>
        if hm : ∃ pq ∈ S', w pq = m then c hm.choose else 0
      have hcW_eq (pq : ℕ × ℕ) (hpq : pq ∈ S') : cW (w pq) = c pq := by
        have hex : ∃ q ∈ S', w q = w pq := ⟨pq, hpq, rfl⟩
        have hch : hex.choose = pq := weight_comb_injective hex.choose_spec.2
        change (if hm : ∃ q ∈ S', w q = w pq then c hm.choose else 0) = c pq
        rw [dite_eq_left hex, hch]
      have hevalW (t : TorusPoints K 2) :
          ∑ m ∈ S'.image w, cW m * (character m t : K) = 0 := by
        rw [Finset.sum_image (fun p₁ _ p₂ _ h => weight_comb_injective h)]
        rw [← heval t]
        refine Finset.sum_congr rfl fun pq hpq => ?_
        rw [hcW_eq pq hpq]
      have hzeroW := linear_indep_characters K hevalW (w (a, b))
        (Finset.mem_image_of_mem w (Finset.mem_insert_self _ _))
      rw [hcW_eq (a, b) (Finset.mem_insert_self _ _)] at hzeroW
      by_cases hab : (a, b) ∈ S
      · have hcab : c (a, b) = g.eval (orbMap K (bidegProj K a b x)) - g.eval (orbMap K x) := by
          simp only [c, ite_true, ite_eq_left hab]
        rw [hcab] at hzeroW
        rw [map_sub, map_sub]; exact hzeroW
      · have hcab : c (a, b) = -g.eval (orbMap K x) := by
          simp only [c, ite_true, ite_eq_right hab, zero_sub]
        rw [hcab, neg_eq_zero] at hzeroW
        have hproj0 : bidegProj K a b x = 0 := by
          apply (basisEquiv K).injective
          apply Finsupp.ext; intro p
          rw [bidegProj_basisEquiv, map_zero, Finsupp.zero_apply]
          by_cases hp : p ∈ (basisEquiv K x).support
          · have hne : ¬ (idxA p = a ∧ idxB p = b) := fun h =>
              hab (Finset.mem_image.mpr ⟨p, hp, Prod.ext h.1 h.2⟩)
            rw [ite_eq_right hne]
          · rw [Finsupp.notMem_support_iff.mp hp, ite_self]
        rw [hproj0, zero_sub, map_neg, map_neg, hzeroW, neg_zero]
    have horb0 : orbMap K (bidegProj K a b x - x) = 0 := by
      apply (group K).separating_of_smooth (reductive K).smooth
      intro g
      rw [map_zero, hcoeff_zero g]
    have hsub0 : bidegProj K a b x - x = 0 :=
      orbMap_injective K (horb0.trans (map_zero (orbMap K)).symm)
    rw [← sub_eq_zero.mp hsub0]
    exact hmem_proj (a, b)
  · exact regular_orbMap_mem_nabla K

/-- Canonical `K`-linear isomorphism `bidegPiece K a b ≃ₗ[K] (oppData K).nabla (a • ω₁ + b • ω₂)`
induced by `(group K).regular ∘ orbMap K`. -/
def bidegEquivNabla (a b : ℕ) :
    bidegPiece K a b ≃ₗ[K] (oppData K).nabla (a • ω₁ + b • ω₂) :=
  LinearEquiv.ofBijective
    { toFun := fun x => ⟨(group K).regular (orbMap K x.val), regular_orbMap_mem_nabla K x.prop⟩
      map_add' := fun x y => Subtype.ext (by
        change (group K).regular (orbMap K (x.val + y.val)) =
          (group K).regular (orbMap K x.val) + (group K).regular (orbMap K y.val)
        rw [map_add, map_add])
      map_smul' := fun c x => Subtype.ext (by
        change (group K).regular (orbMap K (c • x.val)) =
          c • (group K).regular (orbMap K x.val)
        rw [map_smul, map_smul]) }
    ⟨fun x y hxy => by
      apply Subtype.ext
      apply orbMap_injective K
      apply (group K).separating_of_smooth (reductive K).smooth
      exact congrFun (congrArg Subtype.val hxy),
     fun f => by
      obtain ⟨r, hr_reg⟩ := f.prop.1
      change (group K).regular r = f.val at hr_reg
      have hr_R : r ∈ ((group K).coneAction (reductive K).smooth).reducedRight
          (coneEval (X_lie K) (X_rsq K)) := by
        let Y := (group K).coneAction (reductive K).smooth
        let y := coneEval (X_lie K) (X_rsq K)
        rw [Y.reducedRight_eq y ((group K).separating_of_smooth (reductive K).smooth),
          AffineGroup.mem_rightInvariants]
        intro h hh
        have hhU : h ∈ (oppFlag K).Uminus := by
          rw [← stabilizer_X_eq_oppFlag_Uminus]; exact hh
        apply (group K).separating_of_smooth (reductive K).smooth
        intro g
        change (group K).regular ((group K).regularR h r) g = (group K).regular r g
        rw [(group K).regular_right, hr_reg]
        have hinv := f.prop.2.1 g h⁻¹ (oppFlag_Uminus_inv K hhU)
        rwa [inv_inv] at hinv
      obtain ⟨x, hx⟩ := (orbEquivR K).surjective ⟨r, hr_R⟩
      have hxr : orbMap K x = r := congrArg Subtype.val hx
      have hx_mem : x ∈ bidegPiece K a b := by
        rw [← regular_orbMap_mem_nabla_iff K a b x, hxr, hr_reg]
        exact f.prop
      exact ⟨⟨x, hx_mem⟩, Subtype.ext (by
        change (group K).regular (orbMap K x) = f.val; rw [hxr, hr_reg])⟩⟩

theorem bidegEquivNabla_apply (a b : ℕ) (x : bidegPiece K a b) :
    (bidegEquivNabla K a b x).val = (group K).regular (orbMap K x.val) := rfl

/-- The `(a, b)`-bidegree piece of the untwisted cohomology algebra `Untwist K (group K).H`. -/
def untwistBidegPiece (a b : ℕ) : Submodule K (Untwist K (group K).H) :=
  (bidegPiece K a b).map (presentationUntwistH K).toLinearMap

private def bidegToUntwist (a b : ℕ) : bidegPiece K a b ≃ₗ[K] untwistBidegPiece K a b :=
  LinearEquiv.ofBijective
    (((presentationUntwistH K).toLinearMap.domRestrict (bidegPiece K a b)).codRestrict
      (untwistBidegPiece K a b) (fun x => ⟨x.val, x.prop, rfl⟩))
    ⟨fun x y hxy => Subtype.ext ((presentationUntwistH K).injective (congrArg Subtype.val hxy)),
     fun u => by
       rcases u.prop with ⟨x, hx, hxu⟩
       exact ⟨⟨x, hx⟩, Subtype.ext hxu⟩⟩

/-- Canonical `K`-linear isomorphism between the `(a, b)`-bidegree piece of
`Untwist K (group K).H` and `(oppData K).nabla (a • ω₁ + b • ω₂)`. -/
def untwistBidegEquivNabla (a b : ℕ) :
    untwistBidegPiece K a b ≃ₗ[K] (oppData K).nabla (a • ω₁ + b • ω₂) :=
  (bidegToUntwist K a b).symm.trans (bidegEquivNabla K a b)

theorem untwistBidegEquivNabla_apply (a b : ℕ) (u : untwistBidegPiece K a b) :
    (untwistBidegEquivNabla K a b u).val =
      (group K).regular
        (((group K).coneAction (reductive K).smooth).orbitRoot
          (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth)
          (reductive K).smooth u.val) := by
  obtain ⟨x, hx⟩ := (bidegToUntwist K a b).surjective u
  subst hx
  have h1 : untwistBidegEquivNabla K a b (bidegToUntwist K a b x) = bidegEquivNabla K a b x := by
    rw [untwistBidegEquivNabla, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (congrArg Subtype.val h1).trans
    ((bidegEquivNabla_apply K a b x).trans
      (congrArg (group K).regular (orbitRoot_presentationUntwistH K x.val).symm))

private theorem cupUntwist_orbitRoot_act (s : (group K).Smooth)
    (g : (group K).Point K) (u : Untwist K (group K).H) :
    ((group K).coneAction s).orbitRoot (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst s) s
        (((group K).cupUntwist s).act g u) =
      (group K).regularL g
        (((group K).coneAction s).orbitRoot (coneEval (X_lie K) (X_rsq K))
          ((group K).evalHFirst s) s u) :=
  ((group K).coneAction s).orbitRoot_act (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst s) s
    (group K).cupAction ((group K).cup_factors s) ((group K).evalH_rational s) g u

/-- The `(a, b)`-bidegree piece `untwistBidegPiece K a b` is `Sp₄(K)`-stable under the
untwisted rational action `(group K).cupUntwist (reductive K).smooth`, and
`untwistBidegEquivNabla` is `Sp₄(K)`-equivariant with respect to `inducedAct`. -/
theorem untwistBidegPiece_stable_and_equivariant (a b : ℕ) (g : (group K).Point K)
    (u : untwistBidegPiece K a b) :
    ∃ hu : ((group K).cupUntwist (reductive K).smooth).act g u.val ∈ untwistBidegPiece K a b,
      untwistBidegEquivNabla K a b ⟨((group K).cupUntwist (reductive K).smooth).act g u.val, hu⟩ =
        inducedAct (oppData K).weights (a • ω₁ + b • ω₂) g (untwistBidegEquivNabla K a b u) := by
  let v : Untwist K (group K).H := ((group K).cupUntwist (reductive K).smooth).act g u.val
  have hact := cupUntwist_orbitRoot_act K (reductive K).smooth g u.val
  have hu_reg := untwistBidegEquivNabla_apply K a b u
  have hreg :
      (group K).regular
        (((group K).coneAction (reductive K).smooth).orbitRoot
          (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth)
          (reductive K).smooth v) =
      (inducedAct (oppData K).weights (a • ω₁ + b • ω₂) g (untwistBidegEquivNabla K a b u)).val := by
    funext x
    calc (group K).regular _ x
        = (group K).regular ((group K).regularL g _) x := congrFun (congrArg (group K).regular hact) x
      _ = (group K).regular _ (g⁻¹ * x) := (group K).regular_left _ g x
      _ = (untwistBidegEquivNabla K a b u).val (g⁻¹ * x) := (congrFun hu_reg (g⁻¹ * x)).symm
      _ = _ := rfl
  obtain ⟨x, hx⟩ := (presentationUntwistH K).surjective v
  have hrt_x :
      ((group K).coneAction (reductive K).smooth).orbitRoot
        (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth)
        (reductive K).smooth v = orbMap K x := by
    rw [← hx]; exact orbitRoot_presentationUntwistH K x
  have hreg_x : (group K).regular (orbMap K x) =
      (inducedAct (oppData K).weights (a • ω₁ + b • ω₂) g (untwistBidegEquivNabla K a b u)).val :=
    (congrArg (group K).regular hrt_x.symm).trans hreg
  have hx_mem : x ∈ bidegPiece K a b := by
    rw [← regular_orbMap_mem_nabla_iff K a b x, hreg_x]
    exact (inducedAct (oppData K).weights (a • ω₁ + b • ω₂) g (untwistBidegEquivNabla K a b u)).prop
  have hv_mem : v ∈ untwistBidegPiece K a b := ⟨x, hx_mem, hx⟩
  refine ⟨hv_mem, Subtype.ext ?_⟩
  exact (untwistBidegEquivNabla_apply K a b ⟨v, hv_mem⟩).trans hreg

/-! ## Explicit degree-2 bigrading: `∇(2ω₁)` (height 6, dim 10) and `∇(ω₂)` (height 4, dim 5) -/

theorem oppData_height_2ω1 : (oppData K).height (2 • ω₁) = 6 := by
  simpa using oppData_height_comb K 2 0

theorem oppData_degree_2ω1 : (oppData K).degree (2 • ω₁) = 2 := by
  simpa using oppData_degree_comb K 2 0

theorem oppData_height_ω2 : (oppData K).height ω₂ = 4 := by
  simpa using oppData_height_comb K 0 1

theorem oppData_degree_ω2 : (oppData K).degree ω₂ = 2 := by
  simpa using oppData_degree_comb K 0 1

theorem finrank_nabla_2ω1 : Module.finrank K ((oppData K).nabla (2 • ω₁)) = 10 := by
  have hw : (2 : ℕ) • ω₁ + (0 : ℕ) • ω₂ = 2 • ω₁ := by simp
  have h := (bidegEquivNabla K 2 0).finrank_eq
  rw [hw, finrank_bidegPiece_20] at h
  exact h.symm

theorem finrank_nabla_ω2 : Module.finrank K ((oppData K).nabla ω₂) = 5 := by
  have hw : (0 : ℕ) • ω₁ + (1 : ℕ) • ω₂ = ω₂ := by simp
  have h := (bidegEquivNabla K 0 1).finrank_eq
  rw [hw, finrank_bidegPiece_01] at h
  exact h.symm

theorem untwistBidegPiece_20_eq_span_vv :
    untwistBidegPiece K 2 0 =
      Submodule.span K
        {u : Untwist K (group K).H |
          ∃ i j : Fin 4, u = Untwist.of K (group K).H (vH K i * vH K j)} := by
  rw [untwistBidegPiece, bidegPiece_20_eq_span_vv, Submodule.map_span]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩
    refine ⟨i, j, ?_⟩
    change presentationUntwistH K (vB K i * vB K j) = Untwist.of K (group K).H (vH K i * vH K j)
    rw [map_mul, presentationUntwistH_vB, presentationUntwistH_vB, ← map_mul]
  · rintro ⟨i, j, rfl⟩
    refine ⟨vB K i * vB K j, ⟨i, j, rfl⟩, ?_⟩
    change presentationUntwistH K (vB K i * vB K j) = Untwist.of K (group K).H (vH K i * vH K j)
    rw [map_mul, presentationUntwistH_vB, presentationUntwistH_vB, ← map_mul]

theorem untwistBidegPiece_01_eq_span_p :
    untwistBidegPiece K 0 1 =
      Submodule.span K
        {Untwist.of K (group K).H (pH K 0 1), Untwist.of K (group K).H (pH K 0 2),
         Untwist.of K (group K).H (pH K 0 3), Untwist.of K (group K).H (pH K 1 2),
         Untwist.of K (group K).H (pH K 1 3)} := by
  rw [untwistBidegPiece, bidegPiece_01_eq_span_p, Submodule.map_span]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · left; exact presentationUntwistH_pB K 0 1
    · right; left; exact presentationUntwistH_pB K 0 2
    · right; right; left; exact presentationUntwistH_pB K 0 3
    · right; right; right; left; exact presentationUntwistH_pB K 1 2
    · right; right; right; right; exact presentationUntwistH_pB K 1 3
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨pB K 0 1, Or.inl rfl, presentationUntwistH_pB K 0 1⟩
    · exact ⟨pB K 0 2, Or.inr (Or.inl rfl), presentationUntwistH_pB K 0 2⟩
    · exact ⟨pB K 0 3, Or.inr (Or.inr (Or.inl rfl)), presentationUntwistH_pB K 0 3⟩
    · exact ⟨pB K 1 2, Or.inr (Or.inr (Or.inr (Or.inl rfl))), presentationUntwistH_pB K 1 2⟩
    · exact ⟨pB K 1 3, Or.inr (Or.inr (Or.inr (Or.inr rfl))), presentationUntwistH_pB K 1 3⟩

private theorem untwist_of_mem_of_span {S : Set (group K).H}
    {V : Submodule K (Untwist K (group K).H)}
    (hS : ∀ g ∈ S, Untwist.of K (group K).H g ∈ V)
    {a : (group K).H} (ha : a ∈ Submodule.span K S) :
    Untwist.of K (group K).H a ∈ V := by
  refine Submodule.span_induction hS ?_ ?_ ?_ ha
  · rw [map_zero]; exact Submodule.zero_mem V
  · intro _ _ _ _ hx hy; rw [map_add]; exact Submodule.add_mem V hx hy
  · intro c x _ hx
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
    rw [← hr, ← Untwist.smul_of]
    exact Submodule.smul_mem V r hx

omit [CharP K 2] [IsAlgClosed K] in
private theorem map_span_le_of_eq {M : Type} [AddCommGroup M] [Module K M]
    (f : B' K →ₗ[K] M) (S : Set (B' K)) (T : Set M) (h : ∀ x ∈ S, f x ∈ T)
    {y : B' K} (hy : y ∈ Submodule.span K S) : f y ∈ Submodule.span K T := by
  refine Submodule.span_induction (fun x hx => Submodule.subset_span (h x hx))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy

omit [IsAlgClosed K] in
private theorem presH_vv (i j : Fin 4) : presH K (vB K i * vB K j) = vH K i * vH K j :=
  (map_mul (presH K) _ _).trans (congrArg₂ (· * ·) (presH_vB K i) (presH_vB K j))

omit [IsAlgClosed K] in
private theorem presH_bideg20_mem_span {y : B' K} (hy : y ∈ bidegPiece K 2 0) :
    presH K y ∈ Submodule.span K {h : (group K).H | ∃ i j : Fin 4, h = vH K i * vH K j} := by
  rw [bidegPiece_20_eq_span_vv] at hy
  exact map_span_le_of_eq K (presH K).toLinearMap _ _
    (by rintro _ ⟨i, j, rfl⟩; exact ⟨i, j, presH_vv K i j⟩) hy

omit [IsAlgClosed K] in
private theorem presH_bideg01_mem_span {y : B' K} (hy : y ∈ bidegPiece K 0 1) :
    presH K y ∈ Submodule.span K {pH K 0 1, pH K 0 2, pH K 0 3, pH K 1 2, pH K 1 3} := by
  rw [bidegPiece_01_eq_span_p] at hy
  exact map_span_le_of_eq K (presH K).toLinearMap _ _
    (by
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl (presH_pB K 0 1)
      · exact Or.inr (Or.inl (presH_pB K 0 2))
      · exact Or.inr (Or.inr (Or.inl (presH_pB K 0 3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (presH_pB K 1 2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (presH_pB K 1 3))))) hy

omit [IsAlgClosed K] in
private theorem vv_mem_Hq_2 (i j : Fin 4) : vH K i * vH K j ∈ (group K).Hq 2 := by
  rw [← (group K).comparison_mem_iff]
  have hcomp : (group K).comparison (vH K i * vH K j) = vCls K i * vCls K j :=
    (map_mul (group K).comparison (vH K i) (vH K j)).trans
      (congrArg₂ (· * ·) ((group K).comparison.apply_symm_apply (vCls K i))
        ((group K).comparison.apply_symm_apply (vCls K j)))
  rw [hcomp]
  exact Symbol.polyPiece_mul (vCls_mem_piece K i) (vCls_mem_piece K j)

theorem untwist_Hq_2_eq_sup :
    Untwist.sub ((group K).Hq 2) = untwistBidegPiece K 2 0 ⊔ untwistBidegPiece K 0 1 := by
  apply le_antisymm
  · intro u hu
    obtain ⟨y, hy⟩ := (presentationH K).surjective (Untwist.val u)
    have hy_deg : y ∈ degPiece K 2 := (presentationH_mem_Hq K 2 y).mpr (hy.symm ▸ hu)
    rw [degPiece_two_eq_sup] at hy_deg
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy_deg
    have hu1 : Untwist.of K (group K).H (presH K y1) ∈ untwistBidegPiece K 2 0 := by
      apply untwist_of_mem_of_span K _ (presH_bideg20_mem_span K hy1)
      rintro _ ⟨i, j, rfl⟩
      rw [untwistBidegPiece_20_eq_span_vv]
      exact Submodule.subset_span ⟨i, j, rfl⟩
    have hu2 : Untwist.of K (group K).H (presH K y2) ∈ untwistBidegPiece K 0 1 := by
      apply untwist_of_mem_of_span K _ (presH_bideg01_mem_span K hy2)
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      · rw [untwistBidegPiece_01_eq_span_p]; exact Submodule.subset_span (Or.inl rfl)
      · rw [untwistBidegPiece_01_eq_span_p]; exact Submodule.subset_span (Or.inr (Or.inl rfl))
      · rw [untwistBidegPiece_01_eq_span_p]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
      · rw [untwistBidegPiece_01_eq_span_p]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [untwistBidegPiece_01_eq_span_p]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hof_add (a b : (group K).H) :
        Untwist.of K (group K).H (a + b) =
          Untwist.of K (group K).H a + Untwist.of K (group K).H b := rfl
    have hy' : presH K (y1 + y2) = Untwist.val u := hy
    have hu_eq : u = Untwist.of K (group K).H (presH K y1) +
        Untwist.of K (group K).H (presH K y2) := by
      rw [← hof_add, ← map_add (presH K), hy', Untwist.of_val]
    rw [hu_eq]
    exact Submodule.add_mem_sup hu1 hu2
  · refine sup_le ?_ ?_
    · rw [untwistBidegPiece_20_eq_span_vv, Submodule.span_le]
      rintro _ ⟨i, j, rfl⟩
      exact vv_mem_Hq_2 K i j
    · rw [untwistBidegPiece_01_eq_span_p, Submodule.span_le]
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      · exact pH_mem_Hq K 0 1
      · exact pH_mem_Hq K 0 2
      · exact pH_mem_Hq K 0 3
      · exact pH_mem_Hq K 1 2
      · exact pH_mem_Hq K 1 3

theorem untwistBidegPiece_20_disjoint_01 :
    Disjoint (untwistBidegPiece K 2 0) (untwistBidegPiece K 0 1) := by
  rw [Submodule.disjoint_def]
  rintro u ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy : x = y := (presentationUntwistH K).injective hyx.symm
  subst hxy
  have hx0 : x = 0 := (Submodule.disjoint_def.mp (bidegPiece_disjoint K (Or.inl (by decide)))) x hx hy
  rw [hx0, map_zero]

end BigradingNabla

end
end CharTwo.Sp4
