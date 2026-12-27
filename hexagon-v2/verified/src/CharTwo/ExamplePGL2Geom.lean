import CharTwo.ExamplePGL2Proj
import CharTwo.SymbolPGLTate
import CharTwo.LocalUniversal
import CharTwo.LocalPolynomialDimension
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Geometry of the `PGL₂` involution locus `ℙ² \ {a² = bc}`

Over any field `K` of characteristic two, we develop the `ℤ`-grading on
`Loc K = Localization.Away (X₀² + X₁ X₂)`, characterize `ProjComplement K` as
its degree-0 subalgebra, and prove that `ProjComplement K` and
`(PGL2.group K).Involutions` are:
* integral domains (`proj_domain`, `involutions_domain`),
* normal / integrally closed (`proj_normal`, `involutions_normal`),
* of Krull dimension `2` (`proj_dim`, `involutions_dim`), and
* formally smooth over `K` (`proj_smooth`, `involutions_smooth`), via an explicit
  polynomial rank-1 lift `M = A J A Jᵀ A` on square-zero thickenings.
-/
namespace CharTwo.PGL2.Cotner
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial

/-! ### Homogeneous grading on `Loc K` -/

theorem conic_isHomogeneous (K : Type) [CommRing K] : (conic K).IsHomogeneous 2 := by
  have h0 : (X (0 : Fin 3) ^ 2 : P3 K).IsHomogeneous 2 := (isHomogeneous_X K (0 : Fin 3)).pow 2
  have h12 : (X (1 : Fin 3) * X (2 : Fin 3) : P3 K).IsHomogeneous 2 :=
    (isHomogeneous_X K (1 : Fin 3)).mul (isHomogeneous_X K (2 : Fin 3))
  exact h0.add h12

theorem conic_pow_isHomogeneous (K : Type) [CommRing K] (m : ℕ) :
    (conic K ^ m).IsHomogeneous (2 * m) := by
  simpa [mul_comm] using (conic_isHomogeneous K).pow m

theorem homogeneousComponent_mul_homogeneous {K : Type} [CommRing K]
    {H F : P3 K} {k : ℕ} (hH : H.IsHomogeneous k) (m : ℕ) :
    homogeneousComponent m (H * F) =
      if k ≤ m then H * homogeneousComponent (m - k) F else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent F, Finset.mul_sum]
  rw [map_sum]
  have hterm (i : ℕ) :
      homogeneousComponent m (H * homogeneousComponent i F) =
        if m = k + i then H * homogeneousComponent i F else 0 := by
    have hi : (H * homogeneousComponent i F).IsHomogeneous (k + i) :=
      hH.mul (homogeneousComponent_isHomogeneous i F)
    exact homogeneousComponent_of_mem hi
  simp_rw [hterm]
  split_ifs with hkm
  · by_cases hlt : m - k < F.totalDegree + 1
    · rw [Finset.sum_eq_single (m - k)]
      · rw [ite_eq_left (by omega)]
      · intro i _ hne
        rw [ite_eq_right (by omega)]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hlt) hmem
    · have hgt : F.totalDegree < m - k := by omega
      have h0 : homogeneousComponent (m - k) F = 0 :=
        homogeneousComponent_eq_zero (m - k) F hgt
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i < F.totalDegree + 1 := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega)]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right (by omega)]

section Grading
variable (K : Type) [Field K]

/-- Choose the exponent `m` such that `s = conic^m`. -/
def powExp (s : Submonoid.powers (conic K)) : ℕ := s.property.choose

theorem powExp_spec (s : Submonoid.powers (conic K)) :
    (s : P3 K) = conic K ^ powExp K s := s.property.choose_spec.symm

theorem qInv_pow_eq (s : Submonoid.powers (conic K)) :
    qInv K ^ powExp K s * ι K s = 1 := by
  rw [powExp_spec, map_pow, ← mul_pow, qInv_mul_conic, one_pow]

theorem mk_eq_mul_qInv (F : P3 K) (s : Submonoid.powers (conic K)) :
    Localization.mk F s = ι K F * qInv K ^ powExp K s := by
  have hu : IsUnit (ι K s) := by
    rw [powExp_spec, map_pow]
    exact (conicUnit K).isUnit.pow _
  apply hu.mul_right_cancel
  rw [mul_assoc, mul_comm (qInv K ^ powExp K s), mul_comm (ι K s),
    ← mul_assoc, mul_assoc (ι K F), qInv_pow_eq, mul_one, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec (Loc K) F s

private def degPartAux (d : ℤ) (F : P3 K) (s : Submonoid.powers (conic K)) : Loc K :=
  if 0 ≤ d + 2 * (powExp K s : ℤ) then
    ι K (homogeneousComponent (d + 2 * (powExp K s : ℤ)).toNat F) * qInv K ^ powExp K s
  else 0

private theorem powExp_of_pow (m : ℕ) :
    powExp K ⟨conic K ^ m, m, rfl⟩ = m := by
  let s : Submonoid.powers (conic K) := ⟨conic K ^ m, m, rfl⟩
  have hpow : conic K ^ powExp K s = conic K ^ m := (powExp_spec K s).symm
  let ev : P3 K →ₐ[K] Polynomial K := aeval ![Polynomial.X, 0, 0]
  have hev : ev (conic K) = Polynomial.X ^ 2 := by
    simp [ev, conic]
  have hdeg : (Polynomial.X : Polynomial K) ^ (2 * powExp K s) = Polynomial.X ^ (2 * m) := by
    rw [pow_mul, pow_mul, ← hev, ← map_pow, ← map_pow, hpow]
  have hnd := congrArg Polynomial.natDegree hdeg
  simp only [Polynomial.natDegree_X_pow] at hnd
  change powExp K s = m
  omega

private theorem degPartAux_eq (d : ℤ) (F : P3 K) (m : ℕ) :
    degPartAux K d F ⟨conic K ^ m, m, rfl⟩ =
      if 0 ≤ d + 2 * (m : ℤ) then
        ι K (homogeneousComponent (d + 2 * (m : ℤ)).toNat F) * qInv K ^ m
      else 0 := by
  dsimp only [degPartAux]
  rw [powExp_of_pow K m]

private theorem degPartAux_sound (d : ℤ) (a₁ a₂ : P3 K)
    (b₁ b₂ : Submonoid.powers (conic K))
    (h : Localization.r (Submonoid.powers (conic K)) (a₁, b₁) (a₂, b₂)) :
    degPartAux K d a₁ b₁ = degPartAux K d a₂ b₂ := by
  obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
  have hc0 : (c : P3 K) ≠ 0 := by
    rw [powExp_spec K c]
    exact pow_ne_zero _ (conic_ne_zero K)
  have heq : (b₂ : P3 K) * a₁ = (b₁ : P3 K) * a₂ := mul_left_cancel₀ hc0 hc
  rw [powExp_spec K b₁, powExp_spec K b₂] at heq
  let m₁ := powExp K b₁
  let m₂ := powExp K b₂
  change degPartAux K d a₁ b₁ = degPartAux K d a₂ b₂
  have h1 : IsUnit (((conicUnit K ^ (m₁ + m₂) : (Loc K)ˣ) : Loc K)) :=
    (conicUnit K ^ (m₁ + m₂)).isUnit
  apply h1.mul_left_cancel
  have hval : ((conicUnit K ^ (m₁ + m₂) : (Loc K)ˣ) : Loc K) =
      ι K (conic K) ^ m₁ * ι K (conic K) ^ m₂ := by
    rw [Units.val_pow_eq_pow_val, conicUnit_val, pow_add]
  rw [hval]
  have hcancel (m n : ℕ) (p : P3 K) :
      (ι K (conic K) ^ m * ι K (conic K) ^ n) * (ι K p * qInv K ^ m) =
        ι K (conic K ^ n * p) := by
    rw [map_mul, map_pow]
    have hm : ι K (conic K) ^ m * qInv K ^ m = 1 := by
      rw [← mul_pow, conic_mul_qInv, one_pow]
    calc
      (ι K (conic K) ^ m * ι K (conic K) ^ n) * (ι K p * qInv K ^ m)
          = (ι K (conic K) ^ m * qInv K ^ m) * (ι K (conic K) ^ n * ι K p) := by ring
      _ = ι K (conic K) ^ n * ι K p := by rw [hm, one_mul]
  have hcancel' (m n : ℕ) (p : P3 K) :
      (ι K (conic K) ^ n * ι K (conic K) ^ m) * (ι K p * qInv K ^ m) =
        ι K (conic K ^ n * p) := by
    rw [mul_comm (ι K (conic K) ^ n)]
    exact hcancel m n p
  simp only [degPartAux]
  change (ι K (conic K) ^ m₁ * ι K (conic K) ^ m₂) *
      (if 0 ≤ d + 2 * (m₁ : ℤ) then
        ι K (homogeneousComponent (d + 2 * (m₁ : ℤ)).toNat a₁) * qInv K ^ m₁ else 0) =
    (ι K (conic K) ^ m₁ * ι K (conic K) ^ m₂) *
      (if 0 ≤ d + 2 * (m₂ : ℤ) then
        ι K (homogeneousComponent (d + 2 * (m₂ : ℤ)).toNat a₂) * qInv K ^ m₂ else 0)
  by_cases ht : 0 ≤ d + 2 * (m₁ : ℤ) + 2 * (m₂ : ℤ)
  · let M := (d + 2 * (m₁ : ℤ) + 2 * (m₂ : ℤ)).toNat
    have hcomp : homogeneousComponent M (conic K ^ m₂ * a₁) =
        homogeneousComponent M (conic K ^ m₁ * a₂) := congrArg (homogeneousComponent M) heq
    rw [homogeneousComponent_mul_homogeneous (conic_pow_isHomogeneous K m₂),
      homogeneousComponent_mul_homogeneous (conic_pow_isHomogeneous K m₁)] at hcomp
    have hL :
        (ι K (conic K) ^ m₁ * ι K (conic K) ^ m₂) *
          (if 0 ≤ d + 2 * (m₁ : ℤ) then
            ι K (homogeneousComponent (d + 2 * (m₁ : ℤ)).toNat a₁) * qInv K ^ m₁ else 0) =
        ι K (if 2 * m₂ ≤ M then conic K ^ m₂ * homogeneousComponent (M - 2 * m₂) a₁ else 0) := by
      split_ifs with h1' h2' h2'
      · rw [hcancel m₁ m₂]
        have heqN : (d + 2 * (m₁ : ℤ)).toNat = M - 2 * m₂ := by omega
        rw [heqN]
      · exfalso; omega
      · exfalso; omega
      · rw [mul_zero, map_zero]
    have hR :
        (ι K (conic K) ^ m₁ * ι K (conic K) ^ m₂) *
          (if 0 ≤ d + 2 * (m₂ : ℤ) then
            ι K (homogeneousComponent (d + 2 * (m₂ : ℤ)).toNat a₂) * qInv K ^ m₂ else 0) =
        ι K (if 2 * m₁ ≤ M then conic K ^ m₁ * homogeneousComponent (M - 2 * m₁) a₂ else 0) := by
      split_ifs with h1' h2' h2'
      · rw [hcancel' m₂ m₁]
        have heqN : (d + 2 * (m₂ : ℤ)).toNat = M - 2 * m₁ := by omega
        rw [heqN]
      · exfalso; omega
      · exfalso; omega
      · rw [mul_zero, map_zero]
    rw [hL, hR, hcomp]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

/-- Degree-`d` homogeneous projection on `Loc K`. -/
def degPartFun (d : ℤ) (x : Loc K) : Loc K :=
  Localization.liftOn x (degPartAux K d) (fun h => degPartAux_sound K d _ _ _ _ h)

theorem degPartFun_mul_qInv (d : ℤ) (F : P3 K) (m : ℕ) :
    degPartFun K d (ι K F * qInv K ^ m) =
      if 0 ≤ d + 2 * (m : ℤ) then
        ι K (homogeneousComponent (d + 2 * (m : ℤ)).toNat F) * qInv K ^ m
      else 0 := by
  let s : Submonoid.powers (conic K) := ⟨conic K ^ m, m, rfl⟩
  have hmk : ι K F * qInv K ^ m = Localization.mk F s := by
    rw [mk_eq_mul_qInv, powExp_of_pow K m]
  rw [hmk, degPartFun, Localization.liftOn_mk]
  exact degPartAux_eq K d F m

/-- Every element of `Loc K` can be written as `ι K F * qInv K ^ m`. -/
theorem exists_mul_qInv (x : Loc K) : ∃ (F : P3 K) (m : ℕ), x = ι K F * qInv K ^ m := by
  induction x using Localization.induction_on with
  | H p =>
    rcases p with ⟨F, s⟩
    exact ⟨F, powExp K s, mk_eq_mul_qInv K F s⟩

/-- Degree-`d` projection as a `K`-linear map `Loc K →ₗ[K] Loc K`. -/
def degPart (d : ℤ) : Loc K →ₗ[K] Loc K where
  toFun := degPartFun K d
  map_add' x y := by
    obtain ⟨F, m, rfl⟩ := exists_mul_qInv K x
    obtain ⟨G, n, rfl⟩ := exists_mul_qInv K y
    have hF : ι K F * qInv K ^ m = ι K (F * conic K ^ n) * qInv K ^ (m + n) := by
      rw [map_mul, map_pow, pow_add]
      have h1 : ι K (conic K) ^ n * qInv K ^ n = 1 := by rw [← mul_pow, conic_mul_qInv, one_pow]
      calc
        ι K F * qInv K ^ m = ι K F * (ι K (conic K) ^ n * qInv K ^ n) * qInv K ^ m := by
          rw [h1, mul_one]
        _ = ι K F * ι K (conic K) ^ n * (qInv K ^ m * qInv K ^ n) := by ring
    have hG : ι K G * qInv K ^ n = ι K (G * conic K ^ m) * qInv K ^ (m + n) := by
      rw [map_mul, map_pow, pow_add]
      have h1 : ι K (conic K) ^ m * qInv K ^ m = 1 := by rw [← mul_pow, conic_mul_qInv, one_pow]
      calc
        ι K G * qInv K ^ n = ι K G * (ι K (conic K) ^ m * qInv K ^ m) * qInv K ^ n := by
          rw [h1, mul_one]
        _ = ι K G * ι K (conic K) ^ m * (qInv K ^ m * qInv K ^ n) := by ring
    rw [hF, hG, ← add_mul, ← map_add, degPartFun_mul_qInv, degPartFun_mul_qInv, degPartFun_mul_qInv]
    split_ifs with h
    · rw [map_add, map_add, add_mul]
    · rw [add_zero]
  map_smul' c x := by
    obtain ⟨F, m, rfl⟩ := exists_mul_qInv K x
    have hc : c • (ι K F * qInv K ^ m) = ι K (c • F) * qInv K ^ m := by
      rw [map_smul, smul_mul_assoc]
    rw [hc, degPartFun_mul_qInv, degPartFun_mul_qInv, RingHom.id_apply]
    split_ifs with h
    · rw [map_smul, map_smul, smul_mul_assoc]
    · rw [smul_zero]

theorem degPart_mul_qInv (d : ℤ) (F : P3 K) (m : ℕ) :
    degPart K d (ι K F * qInv K ^ m) =
      if 0 ≤ d + 2 * (m : ℤ) then
        ι K (homogeneousComponent (d + 2 * (m : ℤ)).toNat F) * qInv K ^ m
      else 0 := degPartFun_mul_qInv K d F m

theorem degPart_hom_mul_qInv {F : P3 K} {k : ℕ} (hF : F.IsHomogeneous k) (m : ℕ) (d : ℤ) :
    degPart K d (ι K F * qInv K ^ m) =
      if d = (k : ℤ) - 2 * (m : ℤ) then ι K F * qInv K ^ m else 0 := by
  rw [degPart_mul_qInv]
  split_ifs with h1 h2 h2
  · have hn : (d + 2 * (m : ℤ)).toNat = k := by omega
    rw [hn, homogeneousComponent_of_mem hF, ite_eq_left rfl]
  · have hn : (d + 2 * (m : ℤ)).toNat ≠ k := by omega
    rw [homogeneousComponent_of_mem hF, ite_eq_right hn, map_zero, zero_mul]
  · exfalso; omega
  · rfl

theorem degPart_gen (i j : Fin 3) (d : ℤ) :
    degPart K d (gen K i j) = if d = 0 then gen K i j else 0 := by
  have h1 : gen K i j = ι K (X i * X j) * qInv K ^ 1 := by
    rw [gen, pow_one, map_mul, mul_comm]
  have hhom : (X i * X j : P3 K).IsHomogeneous 2 :=
    (isHomogeneous_X K i).mul (isHomogeneous_X K j)
  rw [h1, degPart_hom_mul_qInv K hhom 1 d]
  simp

theorem degPart_eq_zero_of_all_zero {x : Loc K} (h : ∀ d : ℤ, degPart K d x = 0) : x = 0 := by
  obtain ⟨F, m, rfl⟩ := exists_mul_qInv K x
  conv_lhs => rw [← sum_homogeneousComponent F, map_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hd := h ((i : ℤ) - 2 * (m : ℤ))
  rw [degPart_mul_qInv] at hd
  have h0 : 0 ≤ ((i : ℤ) - 2 * (m : ℤ)) + 2 * (m : ℤ) := by omega
  rw [ite_eq_left h0] at hd
  have hn : (((i : ℤ) - 2 * (m : ℤ)) + 2 * (m : ℤ)).toNat = i := by omega
  rw [hn] at hd
  exact hd

/-- Pure degree-`a` times pure degree-`b` has pure degree `a + b`. -/
theorem degPart_mul_of_pure {x y : Loc K} {a b : ℤ}
    (hx : ∀ d ≠ a, degPart K d x = 0) (hy : ∀ d ≠ b, degPart K d y = 0) :
    ∀ d ≠ a + b, degPart K d (x * y) = 0 := by
  obtain ⟨F, m, rfl⟩ := exists_mul_qInv K x
  obtain ⟨G, n, rfl⟩ := exists_mul_qInv K y
  have hF : ι K F * qInv K ^ m = degPart K a (ι K F * qInv K ^ m) := by
    symm
    apply sub_eq_zero.mp
    apply degPart_eq_zero_of_all_zero K
    intro d
    rw [map_sub]
    by_cases hda : d = a
    · rw [hda, degPart_mul_qInv]
      split_ifs with h0
      · rw [degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous _ F) m a,
          ite_eq_left (by omega), sub_self]
      · rw [map_zero, sub_self]
    · rw [hx d hda, sub_zero, degPart_mul_qInv]
      split_ifs with h0
      · rw [degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous _ F) m d,
          ite_eq_right (by omega)]
      · rw [map_zero]
  have hG : ι K G * qInv K ^ n = degPart K b (ι K G * qInv K ^ n) := by
    symm
    apply sub_eq_zero.mp
    apply degPart_eq_zero_of_all_zero K
    intro d
    rw [map_sub]
    by_cases hdb : d = b
    · rw [hdb, degPart_mul_qInv]
      split_ifs with h0
      · rw [degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous _ G) n b,
          ite_eq_left (by omega), sub_self]
      · rw [map_zero, sub_self]
    · rw [hy d hdb, sub_zero, degPart_mul_qInv]
      split_ifs with h0
      · rw [degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous _ G) n d,
          ite_eq_right (by omega)]
      · rw [map_zero]
  intro d hd
  rw [hF, hG, degPart_mul_qInv, degPart_mul_qInv]
  split_ifs with h1 h2
  · have hmul : (ι K (homogeneousComponent (a + 2 * (m : ℤ)).toNat F) * qInv K ^ m) *
        (ι K (homogeneousComponent (b + 2 * (n : ℤ)).toNat G) * qInv K ^ n) =
        ι K (homogeneousComponent (a + 2 * (m : ℤ)).toNat F *
          homogeneousComponent (b + 2 * (n : ℤ)).toNat G) * qInv K ^ (m + n) := by
      rw [map_mul, pow_add]; ring
    rw [hmul, degPart_hom_mul_qInv K
      ((homogeneousComponent_isHomogeneous _ F).mul (homogeneousComponent_isHomogeneous _ G))]
    rw [ite_eq_right (by omega)]
  · rw [mul_zero, map_zero]
  · rw [zero_mul, map_zero]
  · rw [zero_mul, map_zero]

/-- Multiplication by a degree-`0` element commutes with `degPart K d`. -/
theorem degPart_mul_degZero {b w : Loc K} (hb : ∀ d ≠ 0, degPart K d b = 0) (d : ℤ) :
    degPart K d (b * w) = b * degPart K d w := by
  obtain ⟨G, n, rfl⟩ := exists_mul_qInv K w
  have hsum : ι K G * qInv K ^ n =
      ∑ i ∈ Finset.range (G.totalDegree + 1), ι K (homogeneousComponent i G) * qInv K ^ n := by
    conv_lhs => rw [← sum_homogeneousComponent G, map_sum, Finset.sum_mul]
  rw [hsum, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let y := ι K (homogeneousComponent i G) * qInv K ^ n
  let e : ℤ := (i : ℤ) - 2 * (n : ℤ)
  have hy : ∀ k ≠ e, degPart K k y = 0 := fun k hk => by
    rw [degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous i G) n k, ite_eq_right hk]
  have hy_e : degPart K e y = y := by
    rw [degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous i G) n e, ite_eq_left rfl]
  by_cases hde : d = e
  · subst hde
    rw [hy_e]
    have hprod : ∀ k ≠ e, degPart K k (b * y) = 0 := fun k hk =>
      degPart_mul_of_pure K hb hy k (by omega)
    symm
    apply sub_eq_zero.mp
    apply degPart_eq_zero_of_all_zero K
    intro k
    rw [map_sub]
    by_cases hke : k = e
    · subst hke
      obtain ⟨H, p, hp⟩ := exists_mul_qInv K (b * y)
      rw [hp, degPart_mul_qInv]
      split_ifs with h0
      · rw [degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous _ H) p e,
          ite_eq_left (by omega), sub_self]
      · rw [map_zero, sub_self]
    · rw [hprod k hke, zero_sub, neg_eq_zero]
      obtain ⟨H, p, hp⟩ := exists_mul_qInv K (b * y)
      rw [hp, degPart_mul_qInv]
      split_ifs with h0
      · rw [degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous _ H) p k,
          ite_eq_right (by omega)]
      · rw [map_zero]
  · rw [hy d hde, mul_zero]
    exact degPart_mul_of_pure K hb hy d (by omega)

private theorem monomial_even_mem_proj :
    ∀ (m : ℕ) (d : Fin 3 →₀ ℕ), (d 0 + d 1 + d 2 = 2 * m) →
      ι K (monomial d (1 : K)) * qInv K ^ m ∈ ProjComplement K
  | 0, d, hd => by
    have h0 : d = 0 := by
      ext i; fin_cases i <;> simp <;> omega
    subst h0
    rw [pow_zero, mul_one, monomial_zero', C_1, map_one]
    exact (ProjComplement K).one_mem
  | m + 1, d, hd => by
    have hex : ∃ i j : Fin 3, 1 ≤ d i ∧ (if i = j then 2 ≤ d i else 1 ≤ d j) := by
      by_cases h0 : 2 ≤ d 0
      · exact ⟨0, 0, by omega, by simp [h0]⟩
      · by_cases h1 : 2 ≤ d 1
        · exact ⟨1, 1, by omega, by simp [h1]⟩
        · by_cases h2 : 2 ≤ d 2
          · exact ⟨2, 2, by omega, by simp [h2]⟩
          · by_cases h01 : 1 ≤ d 0 ∧ 1 ≤ d 1
            · exact ⟨0, 1, h01.1, by simp [h01.2]⟩
            · by_cases h02 : 1 ≤ d 0 ∧ 1 ≤ d 2
              · exact ⟨0, 2, h02.1, by simp [h02.2]⟩
              · exact ⟨1, 2, by omega, by simp; omega⟩
    obtain ⟨i, j, hi, hj⟩ := hex
    let d' : Fin 3 →₀ ℕ := d - Finsupp.single i 1 - Finsupp.single j 1
    have hadd : d' + Finsupp.single i 1 + Finsupp.single j 1 = d := by
      ext k
      simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hik hjk; simp only [ite_true] at hj ⊢; omega
      · subst hik; simp only [ite_true, ite_eq_right hjk]; omega
      · subst hjk; simp only [ite_true, ite_eq_right hik] at hj ⊢; omega
      · simp only [ite_eq_right hik, ite_eq_right hjk]; omega
    have hd' : d' 0 + d' 1 + d' 2 = 2 * m := by
      have hsum := congrArg (fun f : Fin 3 →₀ ℕ => f 0 + f 1 + f 2) hadd
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hsum
      fin_cases i <;> fin_cases j <;> simp at hsum <;> omega
    have hmon : monomial d (1 : K) = monomial d' (1 : K) * (X i * X j) := by
      rw [X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul, ← add_assoc, hadd]
    rw [hmon, map_mul, pow_succ]
    have hmul : ι K (monomial d' 1) * ι K (X i * X j) * (qInv K ^ m * qInv K) =
        (ι K (monomial d' 1) * qInv K ^ m) * gen K i j := by
      rw [gen, map_mul]; ring
    rw [hmul]
    exact (ProjComplement K).mul_mem (monomial_even_mem_proj m d' hd') (projGen K i j).property

theorem homogeneous_even_mem_proj {F : P3 K} {m : ℕ} (hF : F.IsHomogeneous (2 * m)) :
    ι K F * qInv K ^ m ∈ ProjComplement K := by
  rw [F.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = 2 * m := by
    have h1 := hF (Finsupp.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at h1
    simpa using h1
  have hm : monomial d (F.coeff d) = C (F.coeff d) * monomial d 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hm, map_mul, mul_assoc, C_eq_algebraMap, AlgHom.commutes]
  exact (ProjComplement K).mul_mem ((ProjComplement K).algebraMap_mem _)
    (monomial_even_mem_proj K m d hdeg)

/-- `ProjComplement K` is precisely the degree-`0` subalgebra of `Loc K`. -/
theorem mem_proj_iff (x : Loc K) :
    x ∈ ProjComplement K ↔ ∀ d ≠ 0, degPart K d x = 0 := by
  constructor
  · intro hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨i, j⟩, rfl⟩ d hd
      rw [degPart_gen, ite_eq_right hd]
    · intro c d hd
      have hc : algebraMap K (Loc K) c = ι K (C c) * qInv K ^ 0 := by
        rw [pow_zero, mul_one, C_eq_algebraMap, AlgHom.commutes]
      rw [hc, degPart_hom_mul_qInv K (isHomogeneous_C (Fin 3) c) 0 d, ite_eq_right (by omega)]
    · intro a b _ _ ha hb d hd
      rw [map_add, ha d hd, hb d hd, add_zero]
    · intro a b _ _ ha hb d hd
      exact degPart_mul_of_pure K ha hb d (by omega)
  · intro hx
    obtain ⟨F, m, rfl⟩ := exists_mul_qInv K x
    have heq : ι K F * qInv K ^ m = degPart K 0 (ι K F * qInv K ^ m) := by
      symm
      apply sub_eq_zero.mp
      apply degPart_eq_zero_of_all_zero K
      intro d
      rw [map_sub]
      by_cases hd0 : d = 0
      · subst hd0
        rw [degPart_mul_qInv]
        have h0 : 0 ≤ (0 : ℤ) + 2 * (m : ℤ) := by omega
        rw [ite_eq_left h0, degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous _ F) m 0,
          ite_eq_left (by omega), sub_self]
      · rw [hx d hd0, sub_zero, degPart_mul_qInv]
        have h0 : 0 ≤ (0 : ℤ) + 2 * (m : ℤ) := by omega
        rw [ite_eq_left h0, degPart_hom_mul_qInv K (homogeneousComponent_isHomogeneous _ F) m d,
          ite_eq_right (by omega)]
    rw [heq, degPart_mul_qInv]
    have h0 : 0 ≤ (0 : ℤ) + 2 * (m : ℤ) := by omega
    rw [ite_eq_left h0]
    have h2m : ((0 : ℤ) + 2 * (m : ℤ)).toNat = 2 * m := by omega
    rw [h2m]
    exact homogeneous_even_mem_proj K (homogeneousComponent_isHomogeneous (2 * m) F)

/-! ### Domain and normality (integral closure) -/

instance proj_domain : IsDomain (ProjComplement K) := inferInstance

theorem proj_normal : IsIntegrallyClosed (ProjComplement K) := by
  let F3 := FractionRing (P3 K)
  have hq_ne : algebraMap (P3 K) F3 (conic K) ≠ 0 := fun h =>
    conic_ne_zero K (IsFractionRing.injective (P3 K) F3 (h.trans (map_zero _).symm))
  have hqu : IsUnit (algebraMap (P3 K) F3 (conic K)) := IsUnit.mk0 _ hq_ne
  let toF3 : Loc K →+* F3 := IsLocalization.Away.lift (conic K) hqu
  have htoF3_ι (p : P3 K) : toF3 (ι K p) = algebraMap (P3 K) F3 p :=
    IsLocalization.Away.lift_eq (conic K) hqu p
  have htoF3_inj : Function.Injective toF3 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨F, m, rfl⟩ := exists_mul_qInv K x
    have hmul : toF3 (ι K F * qInv K ^ m) * toF3 (ι K (conic K) ^ m) = 0 := by
      rw [hx, zero_mul]
    rw [← map_mul, mul_assoc, ← mul_pow, qInv_mul_conic, one_pow, mul_one, htoF3_ι] at hmul
    have hF : F = 0 := IsFractionRing.injective (P3 K) F3 (hmul.trans (map_zero _).symm)
    rw [hF, map_zero, zero_mul]
  let j : ProjComplement K →+* F3 := toF3.comp (ProjComplement K).val.toRingHom
  have hj_inj : Function.Injective j := htoF3_inj.comp Subtype.val_injective
  let emb : FractionRing (ProjComplement K) →+* F3 := IsFractionRing.lift hj_inj
  have hemb_inj : Function.Injective emb := emb.injective
  have hemb_alg (a : ProjComplement K) :
      emb (algebraMap (ProjComplement K) (FractionRing (ProjComplement K)) a) = toF3 a.val :=
    IsFractionRing.lift_algebraMap hj_inj a
  refine (isIntegrallyClosed_iff (FractionRing (ProjComplement K))).mpr ?_
  intro x hx
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  let n := p.natDegree
  have hcoeff : ∀ i : ℕ, ∃ (F : P3 K) (m : ℕ), (p.coeff i).val = ι K F * qInv K ^ m :=
    fun i => exists_mul_qInv K (p.coeff i).val
  let F_c : ℕ → P3 K := fun i => (hcoeff i).choose
  let m_c : ℕ → ℕ := fun i => (hcoeff i).choose_spec.choose
  have hcm (i : ℕ) : (p.coeff i).val = ι K (F_c i) * qInv K ^ (m_c i) :=
    (hcoeff i).choose_spec.choose_spec
  let M : ℕ := (Finset.range (n + 1)).sup m_c
  let G_c : ℕ → P3 K := fun i => F_c i * conic K ^ (M - m_c i)
  have hG (i : ℕ) (hi : i < n + 1) : (p.coeff i).val = ι K (G_c i) * qInv K ^ M := by
    have hle : m_c i ≤ M := Finset.le_sup (f := m_c) (Finset.mem_range.mpr hi)
    rw [hcm i]
    have hpow : M = m_c i + (M - m_c i) := (Nat.add_sub_of_le hle).symm
    conv_rhs => rw [hpow, pow_add]
    rw [map_mul, map_pow]
    have h1 : ι K (conic K) ^ (M - m_c i) * qInv K ^ (M - m_c i) = 1 := by
      rw [← mul_pow, conic_mul_qInv, one_pow]
    calc
      ι K (F_c i) * qInv K ^ m_c i
          = ι K (F_c i) * (ι K (conic K) ^ (M - m_c i) * qInv K ^ (M - m_c i)) *
              qInv K ^ m_c i := by rw [h1, mul_one]
      _ = ι K (F_c i) * ι K (conic K) ^ (M - m_c i) *
            (qInv K ^ m_c i * qInv K ^ (M - m_c i)) := by ring
  let y : F3 := emb x
  let q : F3 := algebraMap (P3 K) F3 (conic K) ^ M
  have hqM_ne : q ≠ 0 := pow_ne_zero M hq_ne
  let Q_poly : Polynomial (P3 K) :=
    Polynomial.X ^ n +
      ∑ i ∈ Finset.range n,
        Polynomial.C (G_c i * conic K ^ (M * (n - 1 - i))) * Polynomial.X ^ i
  have hQ_monic : Q_poly.Monic := by
    have hdeg_lt : (∑ i ∈ Finset.range n,
        Polynomial.C (G_c i * conic K ^ (M * (n - 1 - i))) * Polynomial.X ^ i).degree <
        (Polynomial.X ^ n : Polynomial (P3 K)).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      exact (Polynomial.degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr hin)
    exact (Polynomial.monic_X_pow n).add_of_left hdeg_lt
  have hQ_eval : Polynomial.eval₂ (algebraMap (P3 K) F3) (q * y) Q_poly = 0 := by
    have hp0 : Polynomial.eval₂ j y p = 0 := by
      have h0 := congrArg emb hp_eval
      rw [map_zero] at h0
      have hhom : emb (Polynomial.aeval x p) = Polynomial.eval₂ j y p := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        refine Polynomial.eval₂_congr ?_ rfl rfl
        ext a
        exact hemb_alg a
      exact hhom.symm.trans h0
    have hsum_p : Polynomial.eval₂ j y p =
        y ^ n + ∑ i ∈ Finset.range n, j (p.coeff i) * y ^ i := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp_monic.coeff_natDegree,
        map_one, one_mul, add_comm]
    rw [hsum_p] at hp0
    have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
        algebraMap (P3 K) F3 (G_c i * conic K ^ (M * (n - 1 - i))) * (q * y) ^ i =
          q ^ n * (j (p.coeff i) * y ^ i) := by
      have hin : i < n := Finset.mem_range.mp hi
      have hjc : q * j (p.coeff i) = algebraMap (P3 K) F3 (G_c i) := by
        change algebraMap (P3 K) F3 (conic K) ^ M * toF3 (p.coeff i).val = _
        rw [hG i (by omega), ← htoF3_ι, ← map_pow, ← map_mul]
        have h1 : ι K (conic K) ^ M * (ι K (G_c i) * qInv K ^ M) = ι K (G_c i) := by
          have hinv : ι K (conic K) ^ M * qInv K ^ M = 1 := by
            rw [← mul_pow, conic_mul_qInv, one_pow]
          calc
            ι K (conic K) ^ M * (ι K (G_c i) * qInv K ^ M)
                = (ι K (conic K) ^ M * qInv K ^ M) * ι K (G_c i) := by ring
            _ = ι K (G_c i) := by rw [hinv, one_mul]
        rw [h1, htoF3_ι]
      rw [map_mul, map_pow, ← hjc, mul_pow]
      have hpow : n = 1 + (n - 1 - i) + i := by omega
      have hqpow : algebraMap (P3 K) F3 (conic K) ^ (M * (n - 1 - i)) = q ^ (n - 1 - i) := by
        rw [pow_mul]
      rw [hqpow]
      calc
        q * j (p.coeff i) * q ^ (n - 1 - i) * (q ^ i * y ^ i)
            = (q ^ 1 * q ^ (n - 1 - i) * q ^ i) * (j (p.coeff i) * y ^ i) := by ring
        _ = q ^ (1 + (n - 1 - i) + i) * (j (p.coeff i) * y ^ i) := by rw [pow_add, pow_add]
        _ = q ^ n * (j (p.coeff i) * y ^ i) := by rw [← hpow]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
    have hsum_eval :
        Polynomial.eval₂ (algebraMap (P3 K) F3) (q * y)
          (∑ i ∈ Finset.range n,
            Polynomial.C (G_c i * conic K ^ (M * (n - 1 - i))) * Polynomial.X ^ i) =
        ∑ i ∈ Finset.range n,
          Polynomial.eval₂ (algebraMap (P3 K) F3) (q * y)
            (Polynomial.C (G_c i * conic K ^ (M * (n - 1 - i))) * Polynomial.X ^ i) :=
      map_sum (Polynomial.eval₂RingHom (algebraMap (P3 K) F3) (q * y)) _ _
    rw [hsum_eval]
    have hrew : ∑ i ∈ Finset.range n,
        Polynomial.eval₂ (algebraMap (P3 K) F3) (q * y)
          (Polynomial.C (G_c i * conic K ^ (M * (n - 1 - i))) * Polynomial.X ^ i) =
        ∑ i ∈ Finset.range n, q ^ n * (j (p.coeff i) * y ^ i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      exact hterm i hi
    rw [hrew, ← Finset.mul_sum, mul_pow, ← mul_add, hp0, mul_zero]
  have hint : IsIntegral (P3 K) (q * y) := ⟨Q_poly, hQ_monic, hQ_eval⟩
  obtain ⟨H, hH⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  let w : Loc K := ι K H * qInv K ^ M
  have htoF3_w : toF3 w = y := by
    apply mul_left_cancel₀ hqM_ne
    have hq_eq : q = toF3 (ι K (conic K) ^ M) := by rw [map_pow, htoF3_ι]
    rw [hq_eq, ← map_mul]
    have h1 : ι K (conic K) ^ M * w = ι K H := by
      have hinv : ι K (conic K) ^ M * qInv K ^ M = 1 := by
        rw [← mul_pow, conic_mul_qInv, one_pow]
      calc
        ι K (conic K) ^ M * (ι K H * qInv K ^ M)
            = (ι K (conic K) ^ M * qInv K ^ M) * ι K H := by ring
        _ = ι K H := by rw [hinv, one_mul]
    rw [h1, htoF3_ι, hH, hq_eq]
  obtain ⟨⟨a, b⟩, hxab⟩ := IsLocalization.surj (nonZeroDivisors (ProjComplement K)) x
  have hbw : b.val.val * w = a.val := by
    apply htoF3_inj
    rw [map_mul, htoF3_w]
    have h1 := congrArg emb hxab
    rw [map_mul, hemb_alg, hemb_alg] at h1
    rw [mul_comm]
    exact h1
  have hw_mem : w ∈ ProjComplement K := by
    rw [mem_proj_iff]
    intro d hd
    have hb0 : b.val.val ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero b.property (Subtype.ext h0)
    have hprod : b.val.val * degPart K d w = 0 := by
      rw [← degPart_mul_degZero K ((mem_proj_iff K b.val.val).mp b.val.property), hbw,
        (mem_proj_iff K a.val).mp a.property d hd]
    exact (mul_eq_zero.mp hprod).resolve_left hb0
  refine ⟨⟨w, hw_mem⟩, hemb_inj ?_⟩
  rw [hemb_alg]
  exact htoF3_w

end Grading

/-! ### Domain, normality, and Krull dimension `2` of `(PGL2.group K).Involutions` -/

section CharTwoGeom
variable (K : Type) [Field K] [CharP K 2]

theorem involutions_domain : IsDomain (PGL2.group K).Involutions :=
  (involutionProjEquiv K).toRingEquiv.toMulEquiv.isDomain (ProjComplement K)

theorem involutions_normal : IsIntegrallyClosed (PGL2.group K).Involutions := by
  have : IsDomain (PGL2.group K).Involutions := involutions_domain K
  have : IsIntegrallyClosed (ProjComplement K) := proj_normal K
  exact IsIntegrallyClosed.of_equiv (involutionProjEquiv K).symm.toRingEquiv

theorem dim_even_ring : ringKrullDim (PGL2.E K) = 2 := by
  have hsq : Local.Squares (PGL2.E K).val.toRingHom := by
    intro p
    refine ⟨⟨p ^ 2, ?_⟩, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← map_pow, C_eq_algebraMap]
      exact (PGL2.E K).algebraMap_mem _
    | add a b ha hb =>
      rw [CharTwo.add_sq]
      exact (PGL2.E K).add_mem ha hb
    | mul_X a i ha =>
      rw [mul_pow]
      refine (PGL2.E K).mul_mem ha ?_
      fin_cases i
      · exact Algebra.subset_adjoin (by simp [PGL2.U])
      · exact Algebra.subset_adjoin (by simp [PGL2.V])
  have hker : RingHom.ker (PGL2.E K).val.toRingHom ≤ nilradical (PGL2.E K) := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h0 : x = 0 := Subtype.ext hx
    rw [h0]
    exact zero_mem _
  have hdim := Local.Squares.dim (f := (PGL2.E K).val.toRingHom) hsq hker
  have h0 : ringKrullDim K = ↑(0 : ℕ) := by
    rw [Nat.cast_zero, ← ringKrullDimZero_iff_ringKrullDim_eq_zero]
    infer_instance
  rw [hdim, Local.mvpoly_dim_fin h0]
  norm_num

theorem involutions_dim : ringKrullDim (PGL2.group K).Involutions = 2 := by
  have hker : RingHom.ker (PGL2.group K).evalT.toRingHom ≤ nilradical (PGL2.group K).T :=
    le_of_eq (Inversion.ker_eval (PGL2.group K).σ (PGL2.group K).involutive)
  have hsq : Local.Squares (PGL2.group K).evalT.toRingHom :=
    Inversion.square_in_range (PGL2.group K).σ (PGL2.group K).involutive
  have h1 := Local.Squares.dim (f := (PGL2.group K).evalT.toRingHom) hsq hker
  have h2 : ringKrullDim (PGL2.group K).T = ringKrullDim (PGL2.E K) :=
    ringKrullDim_eq_of_ringEquiv (PGL2.tate K).toRingEquiv
  rw [← h1, h2, dim_even_ring K]

theorem proj_dim : ringKrullDim (ProjComplement K) = 2 := by
  rw [← ringKrullDim_eq_of_ringEquiv (involutionProjEquiv K).toRingEquiv]
  exact involutions_dim K

end CharTwoGeom

/-! ### Formal smoothness of `ProjComplement K` and `(PGL2.group K).Involutions` -/

/-- Formal smoothness (infinitesimal lifting property for square-zero extensions),
matching `CharTwo.AffineGroup.Smooth`. -/
def SmoothAlgebra (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (p : R →ₐ[K] S),
    Function.Surjective p → (∀ x y : R, p x = 0 → p y = 0 → x * y = 0) →
    ∀ f : A →ₐ[K] S, ∃ g : A →ₐ[K] R, p.comp g = f

section Smoothness
variable (K : Type) [Field K]

private theorem proj_hom_ext {R : Type} [CommRing R] [Algebra K R]
    {g₁ g₂ : ProjComplement K →ₐ[K] R}
    (h : ∀ i j : Fin 3, g₁ (projGen K i j) = g₂ (projGen K i j)) : g₁ = g₂ := by
  apply AlgHom.ext
  rintro ⟨x, hx⟩
  refine Algebra.adjoin_induction (p := fun y hy => g₁ ⟨y, hy⟩ = g₂ ⟨y, hy⟩) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact h i j
  · intro c
    change g₁ (algebraMap K (ProjComplement K) c) = g₂ (algebraMap K (ProjComplement K) c)
    rw [AlgHom.commutes, AlgHom.commutes]
  · intro a b ha hb h1 h2
    change g₁ (⟨a, ha⟩ + ⟨b, hb⟩) = g₂ (⟨a, ha⟩ + ⟨b, hb⟩)
    rw [map_add, map_add, h1, h2]
  · intro a b ha hb h1 h2
    change g₁ (⟨a, ha⟩ * ⟨b, hb⟩) = g₂ (⟨a, ha⟩ * ⟨b, hb⟩)
    rw [map_mul, map_mul, h1, h2]

private theorem chart_lift {R : Type} [CommRing R] [Algebra K R]
    (r : Fin 3 → Fin 3 → R)
    (_hsym : ∀ i j, r i j = r j i)
    (hfund : r 0 0 + r 1 2 = 1)
    (hexch : ∀ i j k l, r i j * r k l = r i k * r j l)
    (i : Fin 3) :
    ∃ g : ProjComplement K →ₐ[K] Localization.Away (r i i),
      ∀ j k : Fin 3, g (projGen K j k) = algebraMap R (Localization.Away (r i i)) (r j k) := by
  let Ri := Localization.Away (r i i)
  let ui : Riˣ := (IsLocalization.Away.algebraMap_isUnit (S := Ri) (r i i)).unit
  obtain ⟨W, _, _, φ, hφ_inj, t, ht⟩ := PGL2.root_extension K ((ui⁻¹ : Riˣ) : Ri)
  let v : Fin 3 → W := fun j => t * φ (algebraMap R Ri (r i j))
  have hv_mul (j k : Fin 3) : v j * v k = φ (algebraMap R Ri (r j k)) := by
    have hmul : v j * v k = (t ^ 2) * φ (algebraMap R Ri (r i j * r i k)) := by
      simp only [v, map_mul]; ring
    rw [hmul, ht, hexch i j i k, map_mul, map_mul, ← mul_assoc, ← map_mul]
    have hinv : ((ui⁻¹ : Riˣ) : Ri) * algebraMap R Ri (r i i) = 1 := ui.inv_val
    rw [hinv, map_one, one_mul]
  let θ : P3 K →ₐ[K] W := aeval v
  have hθ_conic : θ (conic K) = 1 := by
    rw [conic, map_add, map_pow, map_mul, aeval_X, aeval_X, aeval_X, pow_two,
      hv_mul 0 0, hv_mul 1 2, ← map_add, ← map_add, hfund, map_one, map_one]
  have hu : IsUnit (θ.toRingHom (conic K)) := by
    change IsUnit (θ (conic K))
    rw [hθ_conic]
    exact isUnit_one
  let Φ_ring : Loc K →+* W := IsLocalization.Away.lift (conic K) hu
  let Φ : Loc K →ₐ[K] W :=
    { toRingHom := Φ_ring
      commutes' := fun c => by
        change Φ_ring (algebraMap K (Loc K) c) = algebraMap K W c
        rw [IsScalarTower.algebraMap_apply K (P3 K) (Loc K)]
        change IsLocalization.Away.lift (conic K) hu (algebraMap (P3 K) (Loc K) _) = _
        rw [IsLocalization.Away.lift_eq]
        exact θ.commutes c }
  have hΦ_ι (p : P3 K) : Φ (ι K p) = θ p := IsLocalization.Away.lift_eq (conic K) hu p
  have hΦ_qInv : Φ (qInv K) = 1 := by
    have h1 : Φ (qInv K) * Φ (ι K (conic K)) = 1 := by
      rw [← map_mul, qInv_mul_conic, map_one]
    rw [hΦ_ι, hθ_conic, mul_one] at h1
    exact h1
  have hΦ_gen (j k : Fin 3) : Φ (gen K j k) = φ (algebraMap R Ri (r j k)) := by
    rw [gen, map_mul, map_mul, hΦ_qInv, one_mul, hΦ_ι, hΦ_ι, aeval_X, aeval_X]
    exact hv_mul j k
  let ψ : ProjComplement K →ₐ[K] W := Φ.comp (ProjComplement K).val
  have hψ_mem : ∀ x : ProjComplement K, ∃ y : Ri, φ y = ψ x := by
    rintro ⟨x, hx⟩
    refine Algebra.adjoin_induction (p := fun z hz => ∃ y : Ri, φ y = ψ ⟨z, hz⟩) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨j, k⟩, rfl⟩
      exact ⟨algebraMap R Ri (r j k), (hΦ_gen j k).symm⟩
    · intro c
      exact ⟨algebraMap K Ri c, by
        change φ (algebraMap K Ri c) = ψ (algebraMap K (ProjComplement K) c)
        rw [AlgHom.commutes, AlgHom.commutes]⟩
    · rintro a b ha hb ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      exact ⟨y₁ + y₂, by
        change φ (y₁ + y₂) = ψ (⟨a, ha⟩ + ⟨b, hb⟩)
        rw [map_add, map_add, hy₁, hy₂]⟩
    · rintro a b ha hb ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      exact ⟨y₁ * y₂, by
        change φ (y₁ * y₂) = ψ (⟨a, ha⟩ * ⟨b, hb⟩)
        rw [map_mul, map_mul, hy₁, hy₂]⟩
  let g : ProjComplement K →ₐ[K] Ri :=
    { toFun := fun x => (hψ_mem x).choose
      map_one' := hφ_inj (by rw [(hψ_mem 1).choose_spec, map_one, map_one])
      map_mul' := fun x y => hφ_inj (by
        rw [(hψ_mem (x * y)).choose_spec, map_mul, map_mul,
          (hψ_mem x).choose_spec, (hψ_mem y).choose_spec])
      map_zero' := hφ_inj (by rw [(hψ_mem 0).choose_spec, map_zero, map_zero])
      map_add' := fun x y => hφ_inj (by
        rw [(hψ_mem (x + y)).choose_spec, map_add, map_add,
          (hψ_mem x).choose_spec, (hψ_mem y).choose_spec])
      commutes' := fun c => hφ_inj (by
        rw [(hψ_mem _).choose_spec, AlgHom.commutes, AlgHom.commutes]) }
  refine ⟨g, fun j k => hφ_inj ?_⟩
  exact (hψ_mem (projGen K j k)).choose_spec.trans (hΦ_gen j k)

/-- Universal property of `ProjComplement K` on arbitrary (including nonreduced!)
commutative `K`-algebras: any symmetric rank-1 matrix `(r_{ij})` with
`r_{00} + r_{12} = 1` determines a `K`-algebra map `ProjComplement K →ₐ[K] R`. -/
theorem proj_hom_of_rank_one {R : Type} [CommRing R] [Algebra K R]
    (r : Fin 3 → Fin 3 → R)
    (hsym : ∀ i j, r i j = r j i)
    (hfund : r 0 0 + r 1 2 = 1)
    (hexch : ∀ i j k l, r i j * r k l = r i k * r j l) :
    ∃ g : ProjComplement K →ₐ[K] R, ∀ i j : Fin 3, g (projGen K i j) = r i j := by
  let R0 := Localization.Away (r 0 0)
  let R1 := Localization.Away (r 1 1)
  obtain ⟨g0, hg0⟩ := chart_lift K r hsym hfund hexch 0
  obtain ⟨g1, hg1⟩ := chart_lift K r hsym hfund hexch 1
  let d0 : R →ₐ[K] R0 := IsScalarTower.toAlgHom K R R0
  let d1 : R →ₐ[K] R1 := IsScalarTower.toAlgHom K R R1
  let diag : R →ₐ[K] R0 × R1 := d0.prod d1
  have hdiag_inj : Function.Injective diag := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx0 : algebraMap R R0 x = 0 := congrArg Prod.fst hx
    have hx1 : algebraMap R R1 x = 0 := congrArg Prod.snd hx
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (r 0 0)) R0 x).mp hx0
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (r 1 1)) R1 x).mp hx1
    change r 0 0 ^ m * x = 0 at hm
    change r 1 1 ^ n * x = 0 at hn
    let c0 : R := r 0 0 + 2 * r 1 2
    let c1 : R := r 2 2
    have hsum : r 0 0 * c0 + r 1 1 * c1 = 1 := by
      have hsq : r 1 1 * r 2 2 = r 1 2 * r 1 2 := hexch 1 1 2 2
      calc
        r 0 0 * c0 + r 1 1 * c1 = r 0 0 * r 0 0 + 2 * r 0 0 * r 1 2 + r 1 1 * r 2 2 := by
          dsimp [c0, c1]; ring
        _ = r 0 0 * r 0 0 + 2 * r 0 0 * r 1 2 + r 1 2 * r 1 2 := by rw [hsq]
        _ = (r 0 0 + r 1 2) ^ 2 := by ring
        _ = 1 := by rw [hfund, one_pow]
    have hpow : (r 0 0 * c0 + r 1 1 * c1) ^ (m + n) * x = 0 := by
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkm : m ≤ k
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
        have hfac : (r 0 0 * c0) ^ (m + d) * (r 1 1 * c1) ^ (m + n - (m + d)) *
            ↑((m + n).choose (m + d)) * x =
            ((r 0 0 ^ d * c0 ^ (m + d)) * (r 1 1 * c1) ^ (m + n - (m + d)) *
              ↑((m + n).choose (m + d))) * (r 0 0 ^ m * x) := by
          rw [mul_pow, pow_add]; ring
        rw [hfac, hm, mul_zero]
      · have hkn : n ≤ m + n - k := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
        rw [hd]
        have hfac : (r 0 0 * c0) ^ k * (r 1 1 * c1) ^ (n + d) * ↑((m + n).choose k) * x =
            ((r 0 0 * c0) ^ k * (r 1 1 ^ d * c1 ^ (n + d)) * ↑((m + n).choose k)) *
              (r 1 1 ^ n * x) := by
          rw [mul_pow, pow_add]; ring
        rw [hfac, hn, mul_zero]
    rw [hsum, one_pow, one_mul] at hpow
    exact hpow
  let G : ProjComplement K →ₐ[K] R0 × R1 := g0.prod g1
  have hG_mem : ∀ x : ProjComplement K, ∃ y : R, diag y = G x := by
    rintro ⟨x, hx⟩
    refine Algebra.adjoin_induction (p := fun z hz => ∃ y : R, diag y = G ⟨z, hz⟩) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      exact ⟨r i j, Prod.ext (hg0 i j).symm (hg1 i j).symm⟩
    · intro c
      exact ⟨algebraMap K R c, by
        change diag (algebraMap K R c) = G (algebraMap K (ProjComplement K) c)
        rw [AlgHom.commutes, AlgHom.commutes]⟩
    · rintro a b ha hb ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      exact ⟨y₁ + y₂, by
        change diag (y₁ + y₂) = G (⟨a, ha⟩ + ⟨b, hb⟩)
        rw [map_add, map_add, hy₁, hy₂]⟩
    · rintro a b ha hb ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      exact ⟨y₁ * y₂, by
        change diag (y₁ * y₂) = G (⟨a, ha⟩ * ⟨b, hb⟩)
        rw [map_mul, map_mul, hy₁, hy₂]⟩
  let g : ProjComplement K →ₐ[K] R :=
    { toFun := fun x => (hG_mem x).choose
      map_one' := hdiag_inj (by rw [(hG_mem 1).choose_spec, map_one, map_one])
      map_mul' := fun x y => hdiag_inj (by
        rw [(hG_mem (x * y)).choose_spec, map_mul, map_mul,
          (hG_mem x).choose_spec, (hG_mem y).choose_spec])
      map_zero' := hdiag_inj (by rw [(hG_mem 0).choose_spec, map_zero, map_zero])
      map_add' := fun x y => hdiag_inj (by
        rw [(hG_mem (x + y)).choose_spec, map_add, map_add,
          (hG_mem x).choose_spec, (hG_mem y).choose_spec])
      commutes' := fun c => hdiag_inj (by
        rw [(hG_mem _).choose_spec, AlgHom.commutes, AlgHom.commutes]) }
  refine ⟨g, fun i j => hdiag_inj ?_⟩
  exact (hG_mem (projGen K i j)).choose_spec.trans (Prod.ext (hg0 i j) (hg1 i j))

private theorem det_bilinear_identity {R : Type} [CommRing R]
    (ai0 ai1 aj0 aj1 ak0 ak1 al0 al1 c d e : R) :
    (ai0 * c * aj0 + ai0 * d * aj1 + ai1 * d * aj0 + ai1 * e * aj1) *
      (ak0 * c * al0 + ak0 * d * al1 + ak1 * d * al0 + ak1 * e * al1) -
    (ai0 * c * ak0 + ai0 * d * ak1 + ai1 * d * ak0 + ai1 * e * ak1) *
      (aj0 * c * al0 + aj0 * d * al1 + aj1 * d * al0 + aj1 * e * al1) =
    (ai0 * al1 - ai1 * al0) * (c * e - d * d) * (aj0 * ak1 - aj1 * ak0) := by
  let Xm : Matrix (Fin 2) (Fin 2) R := !![ai0, ai1; al0, al1]
  let Cm : Matrix (Fin 2) (Fin 2) R := !![c, d; d, e]
  let Ym : Matrix (Fin 2) (Fin 2) R := !![aj0, ak0; aj1, ak1]
  have h : (Xm * Cm * Ym).det = Xm.det * Cm.det * Ym.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
  have hX : Xm.det = ai0 * al1 - ai1 * al0 := Matrix.det_fin_two_of _ _ _ _
  have hC : Cm.det = c * e - d * d := Matrix.det_fin_two_of _ _ _ _
  have hY : Ym.det = aj0 * ak1 - aj1 * ak0 := by
    rw [Matrix.det_fin_two_of]; ring
  have h00 : (Xm * Cm * Ym) 0 0 = ai0 * c * aj0 + ai0 * d * aj1 + ai1 * d * aj0 + ai1 * e * aj1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Xm, Cm, Ym, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have h01 : (Xm * Cm * Ym) 0 1 = ai0 * c * ak0 + ai0 * d * ak1 + ai1 * d * ak0 + ai1 * e * ak1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Xm, Cm, Ym, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have h10 : (Xm * Cm * Ym) 1 0 = aj0 * c * al0 + aj0 * d * al1 + aj1 * d * al0 + aj1 * e * al1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Xm, Cm, Ym, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have h11 : (Xm * Cm * Ym) 1 1 = ak0 * c * al0 + ak0 * d * al1 + ak1 * d * al0 + ak1 * e * al1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Xm, Cm, Ym, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [Matrix.det_fin_two (Xm * Cm * Ym), h00, h01, h10, h11, hX, hC, hY] at h
  exact h

private theorem smooth_lift_from_prelift {R S : Type} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (p : R →ₐ[K] S)
    (hI : ∀ x y : R, p x = 0 → p y = 0 → x * y = 0)
    (f : ProjComplement K →ₐ[K] S)
    (a : Fin 3 → Fin 3 → R)
    (ha_sym : ∀ i j : Fin 3, a i j = a j i)
    (ha_lift : ∀ i j : Fin 3, p (a i j) = f (projGen K i j)) :
    ∃ g : ProjComplement K →ₐ[K] R, p.comp g = f := by
  let M : Fin 3 → Fin 3 → R := fun i j =>
    a i 0 * a 0 0 * a 0 j + a i 0 * a 0 2 * a 1 j +
      a i 1 * a 0 2 * a 0 j + a i 1 * a 2 2 * a 1 j
  have hM_sym (i j : Fin 3) : M i j = M j i := by
    dsimp only [M]
    rw [ha_sym 0 j, ha_sym 1 j, ha_sym 0 i, ha_sym 1 i]
    ring
  have hM_lift (i j : Fin 3) : p (M i j) = f (projGen K i j) := by
    dsimp only [M]
    simp only [map_add, map_mul, ha_lift]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_add, ← map_add, ← map_add]
    congr 1
    apply Subtype.ext
    change gen K i 0 * gen K 0 0 * gen K 0 j + gen K i 0 * gen K 0 2 * gen K 1 j +
        gen K i 1 * gen K 0 2 * gen K 0 j + gen K i 1 * gen K 2 2 * gen K 1 j = gen K i j
    have hgen :
        gen K i 0 * gen K 0 0 * gen K 0 j + gen K i 0 * gen K 0 2 * gen K 1 j +
          gen K i 1 * gen K 0 2 * gen K 0 j + gen K i 1 * gen K 2 2 * gen K 1 j =
        gen K i j * (gen K 0 0 + gen K 1 2) ^ 2 := by
      simp only [gen]
      generalize ι K (X 0) = x0
      generalize ι K (X 1) = x1
      generalize ι K (X 2) = x2
      generalize ι K (X i) = xi
      generalize ι K (X j) = xj
      generalize qInv K = qi
      ring
    rw [hgen, gen_fundamental, one_pow, mul_one]
  have hminor_ker (i j k l : Fin 3) : p (a i j * a k l - a i k * a j l) = 0 := by
    rw [map_sub, map_mul, map_mul, ha_lift, ha_lift, ha_lift, ha_lift,
      ← map_mul, ← map_mul, projGen_exchange, sub_self]
  have hM_exch (i j k l : Fin 3) : M i j * M k l = M i k * M j l := by
    apply sub_eq_zero.mp
    have hdet : M i j * M k l - M i k * M j l =
        (a i 0 * a l 1 - a i 1 * a l 0) * (a 0 0 * a 2 2 - a 0 2 * a 0 2) *
          (a j 0 * a k 1 - a j 1 * a k 0) := by
      dsimp only [M]
      rw [ha_sym 0 j, ha_sym 1 j, ha_sym 0 k, ha_sym 1 k, ha_sym 0 l, ha_sym 1 l]
      exact det_bilinear_identity (a i 0) (a i 1) (a j 0) (a j 1) (a k 0) (a k 1)
        (a l 0) (a l 1) (a 0 0) (a 0 2) (a 2 2)
    rw [hdet]
    have h1 : p (a i 0 * a l 1 - a i 1 * a l 0) = 0 := by
      have hm := hminor_ker i 0 1 l
      rwa [ha_sym 1 l, ha_sym 0 l] at hm
    have h2 : p (a 0 0 * a 2 2 - a 0 2 * a 0 2) = 0 := hminor_ker 0 0 2 2
    rw [hI _ _ h1 h2, zero_mul]
  let u : R := M 0 0 + M 1 2
  have hu_lift : p u = 1 := by
    rw [map_add, hM_lift, hM_lift, ← map_add, projGen_fundamental, map_one]
  let v : R := 2 - u
  have hv_mul : v * u = 1 := by
    have hδ : p (u - 1) = 0 := by rw [map_sub, hu_lift, map_one, sub_self]
    have hsq : (u - 1) * (u - 1) = 0 := hI _ _ hδ hδ
    have hid : v * u = 1 - (u - 1) * (u - 1) := by dsimp [v]; ring
    rw [hid, hsq, sub_zero]
  have hv_lift : p v = 1 := by
    dsimp [v]
    rw [map_sub, map_ofNat, hu_lift]
    norm_num
  let r : Fin 3 → Fin 3 → R := fun i j => v * M i j
  have hr_sym (i j : Fin 3) : r i j = r j i := congrArg (v * ·) (hM_sym i j)
  have hr_fund : r 0 0 + r 1 2 = 1 := by
    dsimp only [r]
    rw [← mul_add]
    exact hv_mul
  have hr_exch (i j k l : Fin 3) : r i j * r k l = r i k * r j l := by
    dsimp only [r]
    calc
      v * M i j * (v * M k l) = v * v * (M i j * M k l) := by ring
      _ = v * v * (M i k * M j l) := by rw [hM_exch]
      _ = v * M i k * (v * M j l) := by ring
  obtain ⟨g, hg⟩ := proj_hom_of_rank_one K r hr_sym hr_fund hr_exch
  refine ⟨g, proj_hom_ext K fun i j => ?_⟩
  rw [AlgHom.comp_apply, hg i j]
  dsimp only [r]
  rw [map_mul, hv_lift, one_mul, hM_lift]

/-- `ProjComplement K` (`ℙ² \ {a² = bc}`) is formally smooth over `K`. -/
theorem proj_smooth : SmoothAlgebra K (ProjComplement K) := by
  intro R S _ _ _ _ p hp hI f
  have hpick : ∀ i j : Fin 3, ∃ a : R, p a = f (projGen K i j) :=
    fun i j => hp (f (projGen K i j))
  let a0 : Fin 3 → Fin 3 → R := fun i j => (hpick i j).choose
  let a : Fin 3 → Fin 3 → R := fun i j => if i.val ≤ j.val then a0 i j else a0 j i
  have ha_sym (i j : Fin 3) : a i j = a j i := by
    dsimp only [a]
    split_ifs with h1 h2 h2
    · have hij : i = j := Fin.ext (le_antisymm h1 h2)
      rw [hij]
    · rfl
    · rfl
    · omega
  have ha_lift (i j : Fin 3) : p (a i j) = f (projGen K i j) := by
    dsimp only [a]
    split_ifs
    · exact (hpick i j).choose_spec
    · rw [(hpick j i).choose_spec, projGen_comm]
  exact smooth_lift_from_prelift K p hI f a ha_sym ha_lift

/-- The reduced involution locus `(PGL2.group K).Involutions` is formally smooth over `K`. -/
theorem involutions_smooth [CharP K 2] : SmoothAlgebra K (PGL2.group K).Involutions := by
  intro R S _ _ _ _ p hp hI f
  let e := involutionProjEquiv K
  obtain ⟨g, hg⟩ := proj_smooth K p hp hI (f.comp e.symm.toAlgHom)
  refine ⟨g.comp e.toAlgHom, ?_⟩
  ext x
  have h1 := DFunLike.congr_fun hg (e x)
  simpa [AlgHom.comp_apply] using h1

end Smoothness
end
end CharTwo.PGL2.Cotner

