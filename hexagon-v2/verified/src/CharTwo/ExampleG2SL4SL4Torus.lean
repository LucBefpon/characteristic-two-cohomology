import CharTwo.ExampleG2SL4SL4Lie
import CharTwo.VertexTorusTransport
import CharTwo.SymbolSolvableFlag
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Diagonal maximal torus and triangular subgroups of `SL₄`

Constructs the rank-three diagonal torus `diag(t₀, t₁, t₂, (t₀ t₁ t₂)⁻¹)` in `SL₄`,
proves its maximality over any infinite field, and defines the upper-triangular and
lower-triangular subgroups together with their closedness, connectedness, solvability,
and intersection equal to the diagonal torus.
-/
namespace CharTwo.G2SL4.SL4
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice Polynomial

variable (K : Type) [Field K]

def diagMat (t : TorusPoints K 3) : Mat K :=
  .mk (Matrix.diagonal ![(t 0 : K), (t 1 : K), (t 2 : K), (((t 0 * t 1 * t 2)⁻¹ : Kˣ) : K)]) (by
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    change (t 0 : K) * (t 1 : K) * (t 2 : K) * (((t 0 * t 1 * t 2)⁻¹ : Kˣ) : K) = 1
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one])

theorem diagMat_apply (t : TorusPoints K 3) (i j : Fin 4) :
    diagMat K t i j =
      if i = j then ![(t 0 : K), (t 1 : K), (t 2 : K), (((t 0 * t 1 * t 2)⁻¹ : Kˣ) : K)] i else 0 := by
  change Matrix.diagonal _ i j = _
  rw [Matrix.diagonal_apply]

def diagHom : TorusPoints K 3 →* Mat K where
  toFun := diagMat K
  map_one' := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [diagMat_apply]
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [diagMat_apply, mul_apply]
    fin_cases i <;> fin_cases j <;> simp [diagMat_apply, mul_inv_rev]
    ring

theorem det_of_upper {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (hu : ∀ i j : Fin 4, j < i → M i j = 0) :
    M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 := by
  have hbt : M.BlockTriangular id := fun i j hij => hu i j hij
  rw [Matrix.det_of_isUpperTriangular hbt, Fin.prod_univ_four]

theorem det_of_lower {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (hl : ∀ i j : Fin 4, i < j → M i j = 0) :
    M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 := by
  have hbt : M.BlockTriangular OrderDual.toDual := fun i j hij => hl i j hij
  rw [Matrix.det_of_isLowerTriangular M hbt, Fin.prod_univ_four]

private theorem diag_mem_range_iff_aux (g : (group K).Point K) :
    g ∈ (((points K K).symm.toMonoidHom.comp (diagHom K)).range) ↔
      ∀ i j : Fin 4, i ≠ j → points K K g i j = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ i j hij
    change points K K ((points K K).symm (diagMat K t)) i j = 0
    rw [MulEquiv.apply_symm_apply, diagMat_apply, ite_eq_right hij]
  · intro hoff
    have hdet : points K K g 0 0 * points K K g 1 1 * points K K g 2 2 * points K K g 3 3 = 1 := by
      have h1 := (points K K g).prop
      rw [det_of_upper _ (fun i j hij => hoff i j (ne_of_gt hij))] at h1
      exact h1
    have h0 : points K K g 0 0 ≠ 0 := fun h => by
      rw [h, zero_mul, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    have h1 : points K K g 1 1 ≠ 0 := fun h => by
      rw [h, mul_zero, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    have h2 : points K K g 2 2 ≠ 0 := fun h => by
      rw [h, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
    let t : TorusPoints K 3 := ![Units.mk0 _ h0, Units.mk0 _ h1, Units.mk0 _ h2]
    refine ⟨t, (points K K).injective ?_⟩
    rw [show (points K K) (((points K K).symm.toMonoidHom.comp (diagHom K)) t) = diagMat K t from
      MulEquiv.apply_symm_apply _ _]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [diagMat_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      fin_cases i
      · rfl
      · rfl
      · rfl
      · change (((Units.mk0 _ h0 * Units.mk0 _ h1 * Units.mk0 _ h2)⁻¹ : Kˣ) : K) = points K K g 3 3
        have hinv : (points K K g 0 0 * points K K g 1 1 * points K K g 2 2)⁻¹ = points K K g 3 3 :=
          inv_eq_of_mul_eq_one_right hdet
        rw [← hinv, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mul]
        rfl
    · rw [ite_eq_right hij, hoff i j hij]

private theorem eval_poly_diag (p : Poly K) :
    ∃ (S : Finset (Lattice 3)) (c : Lattice 3 → K),
      ∀ t : TorusPoints K 3,
        ((points K K).symm (diagMat K t)).eval (quotient K p) =
          ∑ m ∈ S, c m * (character m t : K) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    by_cases hoff : ∃ i j : Fin 4, i ≠ j ∧ d (i, j) ≠ 0
    · refine ⟨∅, fun _ => 0, fun t => ?_⟩
      rw [Finset.sum_empty]
      change MvPolynomial.aeval (fun p : Index => diagMat K t p.1 p.2)
        (MvPolynomial.monomial d r) = 0
      rw [MvPolynomial.aeval_monomial]
      obtain ⟨i, j, hij, hne⟩ := hoff
      have h0 : (diagMat K t i j) ^ d (i, j) = 0 := by
        rw [diagMat_apply, ite_eq_right hij, zero_pow hne]
      have hmem : (i, j) ∈ d.support := Finsupp.mem_support_iff.mpr hne
      rw [Finsupp.prod, Finset.prod_eq_zero hmem h0, mul_zero]
    · push Not at hoff
      let m : Lattice 3 :=
        ![(d (0, 0) : ℤ) - (d (3, 3) : ℤ),
          (d (1, 1) : ℤ) - (d (3, 3) : ℤ),
          (d (2, 2) : ℤ) - (d (3, 3) : ℤ)]
      refine ⟨{m}, fun _ => r, fun t => ?_⟩
      rw [Finset.sum_singleton]
      change MvPolynomial.aeval (fun p : Index => diagMat K t p.1 p.2)
        (MvPolynomial.monomial d r) = _
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self_apply]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · have hprod : ∏ p : Fin 4 × Fin 4, diagMat K t p.1 p.2 ^ d p =
            (t 0 : K) ^ d (0, 0) * (t 1 : K) ^ d (1, 1) * (t 2 : K) ^ d (2, 2) *
              (((t 0 * t 1 * t 2)⁻¹ : Kˣ) : K) ^ d (3, 3) := by
          rw [Fintype.prod_prod_type]
          have hrow (i : Fin 4) : ∏ j : Fin 4, diagMat K t i j ^ d (i, j) =
              diagMat K t i i ^ d (i, i) := by
            rw [Finset.prod_eq_single i]
            · intro j _ hji; rw [hoff i j hji.symm, pow_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          simp_rw [hrow, Fin.prod_univ_four, diagMat_apply, ite_true]
          rfl
        rw [hprod, character, Fin.prod_univ_three, Units.val_mul, Units.val_mul]
        change (t 0 : K) ^ d (0, 0) * (t 1 : K) ^ d (1, 1) * (t 2 : K) ^ d (2, 2) *
            (((t 0 * t 1 * t 2)⁻¹ : Kˣ) : K) ^ d (3, 3) =
          ((t 0 ^ ((d (0, 0) : ℤ) - (d (3, 3) : ℤ)) : Kˣ) : K) *
            ((t 1 ^ ((d (1, 1) : ℤ) - (d (3, 3) : ℤ)) : Kˣ) : K) *
            ((t 2 ^ ((d (2, 2) : ℤ) - (d (3, 3) : ℤ)) : Kˣ) : K)
        have hcast :
            t 0 ^ d (0, 0) * t 1 ^ d (1, 1) * t 2 ^ d (2, 2) * (t 0 * t 1 * t 2)⁻¹ ^ d (3, 3) =
              t 0 ^ ((d (0, 0) : ℤ) - (d (3, 3) : ℤ)) *
                t 1 ^ ((d (1, 1) : ℤ) - (d (3, 3) : ℤ)) *
                t 2 ^ ((d (2, 2) : ℤ) - (d (3, 3) : ℤ)) := by
          simp only [zpow_sub, zpow_natCast, mul_inv_rev, mul_pow, inv_pow]
          ac_rfl
        have hval := congrArg (fun u : Kˣ => (u : K)) hcast
        simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hval
      · intro p _; rw [pow_zero]
  | add p q hp hq =>
    obtain ⟨S₁, c₁, h₁⟩ := hp
    obtain ⟨S₂, c₂, h₂⟩ := hq
    refine ⟨S₁ ∪ S₂, fun m => (if m ∈ S₁ then c₁ m else 0) + (if m ∈ S₂ then c₂ m else 0),
      fun t => ?_⟩
    rw [map_add, map_add, h₁ t, h₂ t]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_mem]
    rw [Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

def stdTorus : (group K).Torus 3 where
  τ := (points K K).symm.toMonoidHom.comp (diagHom K)
  closed := by
    intro g hg
    have hnot : ¬ ∀ i j : Fin 4, i ≠ j → points K K g i j = 0 :=
      mt (diag_mem_range_iff_aux K g).mpr hg
    push Not at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    refine ⟨fun x => x.eval (entry K i j), ⟨1, fun _ => entry K i j, fun _ => 1, fun _ => by simp⟩,
      hne, fun x hx => (diag_mem_range_iff_aux K x).mp hx i j hij⟩
  regular a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) a
    exact eval_poly_diag K p
  coordinates i := by
    fin_cases i
    · refine ⟨entry K 0 0, fun t => ?_⟩
      change ((points K K).symm (diagMat K t)).eval (entry K 0 0) = (t 0 : K)
      rw [points_symm_eval, diagMat_apply]; simp
    · refine ⟨entry K 1 1, fun t => ?_⟩
      change ((points K K).symm (diagMat K t)).eval (entry K 1 1) = (t 1 : K)
      rw [points_symm_eval, diagMat_apply]; simp
    · refine ⟨entry K 2 2, fun t => ?_⟩
      change ((points K K).symm (diagMat K t)).eval (entry K 2 2) = (t 2 : K)
      rw [points_symm_eval, diagMat_apply]; simp

theorem mem_stdTorus_iff (g : (group K).Point K) :
    g ∈ (stdTorus K).τ.range ↔ ∀ i j : Fin 4, i ≠ j → points K K g i j = 0 :=
  diag_mem_range_iff_aux K g

theorem stdTorus_apply (t : TorusPoints K 3) (i j : Fin 4) :
    points K K ((stdTorus K).τ t) i j = diagMat K t i j := by
  change points K K ((points K K).symm (diagMat K t)) i j = _
  rw [MulEquiv.apply_symm_apply]

theorem stdTorus_maximal [Infinite K] : (stdTorus K).Maximal := by
  intro l S hle
  apply le_antisymm _ hle
  intro g hg
  rw [mem_stdTorus_iff]
  obtain ⟨a, ha0, ha1⟩ : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
    classical
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  let u : Kˣ := Units.mk0 a ha0
  have hcomm (t : TorusPoints K 3) :
      diagMat K t * points K K g = points K K g * diagMat K t := by
    have ht : (stdTorus K).τ t ∈ S.τ.range := hle ⟨t, rfl⟩
    obtain ⟨s₁, hs₁⟩ := ht
    obtain ⟨s₂, hs₂⟩ := hg
    have hc : (stdTorus K).τ t * g = g * (stdTorus K).τ t := by
      rw [← hs₁, ← hs₂, ← map_mul, ← map_mul, mul_comm s₁ s₂]
    have h := congrArg (points K K) hc
    rw [map_mul, map_mul] at h
    have ht' : points K K ((stdTorus K).τ t) = diagMat K t :=
      Matrix.SpecialLinearGroup.ext _ _ (stdTorus_apply K t)
    rwa [ht'] at h
  have kill (t : TorusPoints K 3) (i j : Fin 4) (hdiff : diagMat K t i i ≠ diagMat K t j j) :
      points K K g i j = 0 := by
    have he := congrArg (fun M : Mat K => M i j) (hcomm t)
    have hl : diagMat K t i i * points K K g i j = points K K g i j * diagMat K t j j := by
      change (∑ k : Fin 4, diagMat K t i k * points K K g k j) =
        ∑ k : Fin 4, points K K g i k * diagMat K t k j at he
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at he
      · exact he
      · intro k _ hkj; rw [diagMat_apply, ite_eq_right hkj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _ hki; rw [diagMat_apply, ite_eq_right hki.symm, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hz : (diagMat K t i i - diagMat K t j j) * points K K g i j = 0 := by
      rw [sub_mul, hl, mul_comm, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hdiff)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact kill ![u, 1, 1] 0 1 (by simp [diagMat_apply, u, ha1])
  · exact kill ![u, 1, 1] 0 2 (by simp [diagMat_apply, u, ha1])
  · exact kill ![u, u⁻¹, 1] 0 3 (by simp [diagMat_apply, u, ha1])
  · exact kill ![u, 1, 1] 1 0 (by simp [diagMat_apply, u, ha1.symm])
  · exact absurd rfl hij
  · exact kill ![1, u, 1] 1 2 (by simp [diagMat_apply, u, ha1])
  · exact kill ![u⁻¹, u, 1] 1 3 (by simp [diagMat_apply, u, ha1])
  · exact kill ![u, 1, 1] 2 0 (by simp [diagMat_apply, u, ha1.symm])
  · exact kill ![1, u, 1] 2 1 (by simp [diagMat_apply, u, ha1.symm])
  · exact absurd rfl hij
  · exact kill ![u⁻¹, 1, u] 2 3 (by simp [diagMat_apply, u, ha1])
  · exact kill ![u, u⁻¹, 1] 3 0 (by simp [diagMat_apply, u, ha1.symm])
  · exact kill ![u⁻¹, u, 1] 3 1 (by simp [diagMat_apply, u, ha1.symm])
  · exact kill ![u⁻¹, 1, u] 3 2 (by simp [diagMat_apply, u, ha1.symm])
  · exact absurd rfl hij

/-! ### Upper and lower triangular subgroups -/

def IsUpper (M : Mat K) : Prop := ∀ i j : Fin 4, j < i → M i j = 0
def IsLower (M : Mat K) : Prop := ∀ i j : Fin 4, i < j → M i j = 0

theorem isUpper_one : IsUpper K (1 : Mat K) := fun i j hij => by
  simp [ne_of_gt hij]

theorem isLower_one : IsLower K (1 : Mat K) := fun i j hij => by
  simp [ne_of_lt hij]

theorem isUpper_mul {x y : Mat K} (hx : IsUpper K x) (hy : IsUpper K y) : IsUpper K (x * y) := by
  intro i j hji
  change ∑ k : Fin 4, x i k * y k j = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with hki | hik
  · rw [hx i k hki, zero_mul]
  · rw [hy k j (lt_of_lt_of_le hji hik), mul_zero]

theorem isLower_mul {x y : Mat K} (hx : IsLower K x) (hy : IsLower K y) : IsLower K (x * y) := by
  intro i j hij
  change ∑ k : Fin 4, x i k * y k j = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge i k with hik | hki
  · rw [hx i k hik, zero_mul]
  · rw [hy k j (lt_of_le_of_lt hki hij), mul_zero]

theorem isUpper_diag_ne_zero {x : Mat K} (hx : IsUpper K x) (i : Fin 4) : x i i ≠ 0 := by
  have hbt : x.val.BlockTriangular id := fun a b hab => hx a b hab
  have hdet : ∏ k : Fin 4, x k k = 1 := (Matrix.det_of_isUpperTriangular hbt).symm.trans x.prop
  intro h
  exact one_ne_zero (hdet.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))

theorem isLower_diag_ne_zero {x : Mat K} (hx : IsLower K x) (i : Fin 4) : x i i ≠ 0 := by
  have hbt : x.val.BlockTriangular OrderDual.toDual := fun a b hab => hx a b hab
  have hdet : ∏ k : Fin 4, x k k = 1 := (Matrix.det_of_isLowerTriangular x.val hbt).symm.trans x.prop
  intro h
  exact one_ne_zero (hdet.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))

theorem isUpper_inv {x : Mat K} (hx : IsUpper K x) : IsUpper K x⁻¹ := by
  have haux : ∀ d : ℕ, ∀ i j : Fin 4, 3 - i.val = d → j < i → x⁻¹ i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hi hji
      have hm := congrArg (fun M : Mat K => M i j) (mul_inv_cancel x)
      change (∑ k : Fin 4, x i k * x⁻¹ k j) = (1 : Matrix (Fin 4) (Fin 4) K) i j at hm
      rw [Finset.sum_eq_single i] at hm
      · simp only [Matrix.one_apply, ite_eq_right (ne_of_gt hji)] at hm
        exact (mul_eq_zero.mp hm).resolve_left (isUpper_diag_ne_zero K hx i)
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hx i k hlt, zero_mul]
        · have hk0 : x⁻¹ k j = 0 := ih (3 - k.val) (by omega) k j rfl (lt_trans hji hgt)
          rw [hk0, mul_zero]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
  exact fun i j hji => haux (3 - i.val) i j rfl hji

theorem isLower_inv {x : Mat K} (hx : IsLower K x) : IsLower K x⁻¹ := by
  have haux : ∀ d : ℕ, ∀ i j : Fin 4, i.val = d → i < j → x⁻¹ i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hi hij
      have hm := congrArg (fun M : Mat K => M i j) (mul_inv_cancel x)
      change (∑ k : Fin 4, x i k * x⁻¹ k j) = (1 : Matrix (Fin 4) (Fin 4) K) i j at hm
      rw [Finset.sum_eq_single i] at hm
      · simp only [Matrix.one_apply, ite_eq_right (ne_of_lt hij)] at hm
        exact (mul_eq_zero.mp hm).resolve_left (isLower_diag_ne_zero K hx i)
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hk0 : x⁻¹ k j = 0 := ih k.val (by omega) k j rfl (lt_trans hlt hij)
          rw [hk0, mul_zero]
        · rw [hx i k hgt, zero_mul]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
  exact fun i j hij => haux i.val i j rfl hij

def upperSubgroup : Subgroup ((group K).Point K) where
  carrier := {g | IsUpper K (points K K g)}
  one_mem' := by change IsUpper K (points K K 1); rw [map_one]; exact isUpper_one K
  mul_mem' {x y} hx hy := by
    change IsUpper K (points K K (x * y)); rw [map_mul]; exact isUpper_mul K hx hy
  inv_mem' {x} hx := by
    change IsUpper K (points K K x⁻¹); rw [map_inv]; exact isUpper_inv K hx

def lowerSubgroup : Subgroup ((group K).Point K) where
  carrier := {g | IsLower K (points K K g)}
  one_mem' := by change IsLower K (points K K 1); rw [map_one]; exact isLower_one K
  mul_mem' {x y} hx hy := by
    change IsLower K (points K K (x * y)); rw [map_mul]; exact isLower_mul K hx hy
  inv_mem' {x} hx := by
    change IsLower K (points K K x⁻¹); rw [map_inv]; exact isLower_inv K hx

theorem torus_le_upper : (stdTorus K).τ.range ≤ upperSubgroup K := by
  rintro _ ⟨t, rfl⟩ i j hij
  rw [stdTorus_apply, diagMat_apply, ite_eq_right (ne_of_gt hij)]

theorem upper_inf_lower : upperSubgroup K ⊓ lowerSubgroup K = (stdTorus K).τ.range := by
  ext g
  rw [Subgroup.mem_inf, mem_stdTorus_iff]
  constructor
  · rintro ⟨hu, hl⟩ i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hl i j hlt
    · exact hu i j hgt
  · intro h
    exact ⟨fun i j hji => h i j (ne_of_gt hji), fun i j hij => h i j (ne_of_lt hij)⟩

theorem upper_closed : (group K).Closed (upperSubgroup K : Set ((group K).Point K)) := by
  intro g hg
  have hnot : ¬ ∀ i j : Fin 4, j < i → points K K g i j = 0 := hg
  push Not at hnot
  obtain ⟨i, j, hji, hne⟩ := hnot
  exact ⟨fun x => x.eval (entry K i j), ⟨1, fun _ => entry K i j, fun _ => 1, fun _ => by simp⟩,
    hne, fun x hx => hx i j hji⟩

theorem upper_solvable : Group.IsSolvable (upperSubgroup K) := by
  let π : Symbol.Action K (upperSubgroup K) (Fin 4 → K) :=
    { toFun := fun g => (points K K g.val).val.mulVecLin
      map_one' := by
        apply LinearMap.ext; intro v; ext i
        change ((points K K 1).val.mulVec v) i = v i
        rw [map_one]; simp
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v; ext i
        change ((points K K (g.val * h.val)).val.mulVec v) i =
          ((points K K g.val).val.mulVec ((points K K h.val).val.mulVec v)) i
        rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec] }
  let W (k : ℕ) : Submodule K (Fin 4 → K) :=
    { carrier := {v | ∀ i : Fin 4, 4 - k ≤ i.val → v i = 0}
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ ha i hi => by simp [ha i hi] }
  have hchain : Symbol.Chain π W 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k g v hv i hi
      change ∑ j : Fin 4, points K K g.val i j * v j = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases lt_or_ge j i with hji | hij
      · rw [g.prop i j hji, zero_mul]
      · rw [hv j (by omega), mul_zero]
    · intro a b hab v hv i hi
      exact hv i (by omega)
    · ext v
      simp only [W, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
      intro i hi; omega
    · intro k hk
      let e : W k ≃ₗ[K] (Fin (4 - k) → K) :=
        { toFun := fun v j => v.val ⟨j.val, by omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun u => ⟨fun i => if h : i.val < 4 - k then u ⟨i.val, h⟩ else 0,
            fun i hi => dite_eq_right (by omega)⟩
          left_inv := fun v => Subtype.ext (funext fun i => by
            dsimp only
            split_ifs with h
            · rfl
            · exact (v.prop i (by omega)).symm)
          right_inv := fun u => funext fun j => dite_eq_left j.isLt }
      rw [e.finrank_eq, Module.finrank_fin_fun]
      omega
  refine hchain.solvable fun g h heq => Subtype.ext ((points K K).injective ?_)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hv := congrFun (LinearMap.congr_fun heq (Pi.single j 1)) i
  change ((points K K g.val).val.mulVec (Pi.single j 1)) i =
    ((points K K h.val).val.mulVec (Pi.single j 1)) i at hv
  simpa [Matrix.mulVec_single] using hv

private def upperUniPath (u : Mat K) : Mat K[X] :=
  .mk (Matrix.of fun i j => (if i = j then (1 : K[X]) else 0) +
      if i < j then X * C (u i j) else 0) (by
    rw [det_of_upper]
    · simp
    · intro i j hji
      have hne : i ≠ j := ne_of_gt hji
      have hnlt : ¬ i < j := not_lt_of_gt hji
      simp [hne, hnlt])

private theorem group_path_regular {f : (group K).Point K → K} (hf : (group K).Regular f)
    (p : (group K).Point K[X]) :
    ∃ q : K[X], ∀ t : K, f (Point.extend (atScalar K t) p) = q.eval t := by
  obtain ⟨n, z, c, h⟩ := hf
  refine ⟨∑ i, C (c i) * p.eval (z i), fun t => ?_⟩
  rw [h, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C]
  change c i * (atScalar K t) (p.eval (z i)) = c i * (p.eval (z i)).eval t
  rw [atScalar_apply]

theorem upper_connected [Infinite K] :
    (group K).Connected (upperSubgroup K : Set ((group K).Point K)) := by
  have htorus := (stdTorus K).connected_points
  have side (U V : Set ((group K).Point K)) (hU : (group K).Closed U) (hV : (group K).Closed V)
      (cover : (upperSubgroup K : Set _) ⊆ U ∪ V)
      (disj : (upperSubgroup K : Set _) ∩ U ∩ V = ∅)
      (ho : (1 : (group K).Point K) ∉ V) :
      (upperSubgroup K : Set _) ⊆ U := by
    have hdisjT : ((stdTorus K).τ.range : Set _) ∩ U ∩ V = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨⟨hx, hxU⟩, hxV⟩
      exact Set.notMem_empty x (disj ▸ ⟨⟨torus_le_upper K hx, hxU⟩, hxV⟩)
    have hTsub : ((stdTorus K).τ.range : Set _) ⊆ U ∪ V := fun x hx => cover (torus_le_upper K hx)
    have hTU : ((stdTorus K).τ.range : Set _) ⊆ U := by
      rcases htorus.2 U V hU hV hTsub hdisjT with h | h
      · exact h
      · exact absurd (h ⟨1, map_one _⟩) ho
    intro g hg
    by_contra hn
    have h0 : points K K g 0 0 ≠ 0 := isUpper_diag_ne_zero K hg 0
    have h1 : points K K g 1 1 ≠ 0 := isUpper_diag_ne_zero K hg 1
    have h2 : points K K g 2 2 ≠ 0 := isUpper_diag_ne_zero K hg 2
    let td : TorusPoints K 3 := ![Units.mk0 _ h0, Units.mk0 _ h1, Units.mk0 _ h2]
    let t : (group K).Point K := (stdTorus K).τ td
    have htT : t ∈ (stdTorus K).τ.range := ⟨_, rfl⟩
    have htU : t ∈ U := hTU htT
    have htV : t ∉ V := fun hv => Set.notMem_empty t (disj ▸ ⟨⟨torus_le_upper K htT, htU⟩, hv⟩)
    have ht_entry (i j : Fin 4) : points K K t i j = diagMat K td i j := stdTorus_apply K _ i j
    let u : (group K).Point K := t⁻¹ * g
    have hu_up : IsUpper K (points K K u) :=
      (upperSubgroup K).mul_mem ((upperSubgroup K).inv_mem (torus_le_upper K htT)) hg
    have hu_diag : ∀ i : Fin 4, points K K u i i = 1 := by
      have hmul : points K K t * points K K u = points K K g := by
        rw [← map_mul, mul_inv_cancel_left]
      have hdi (i : Fin 4) : diagMat K td i i * points K K u i i = points K K g i i := by
        have e := congrArg (fun M : Mat K => M i i) hmul
        change (∑ k : Fin 4, points K K t i k * points K K u k i) = points K K g i i at e
        rw [Finset.sum_eq_single i] at e
        · rwa [ht_entry] at e
        · intro k _ hki; rw [ht_entry, diagMat_apply, ite_eq_right hki.symm, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hd0 : points K K u 0 0 = 1 := by
        have := hdi 0; simp only [diagMat_apply, ite_true, td, Matrix.cons_val_zero, Units.val_mk0] at this
        exact mul_left_cancel₀ h0 (this.trans (mul_one _).symm)
      have hd1 : points K K u 1 1 = 1 := by
        have := hdi 1; simp only [diagMat_apply, ite_true, td, Matrix.cons_val_one, Matrix.cons_val_zero, Units.val_mk0] at this
        exact mul_left_cancel₀ h1 (this.trans (mul_one _).symm)
      have hd2 : points K K u 2 2 = 1 := by
        have := hdi 2
        simp only [diagMat_apply, ite_true, td, Matrix.cons_val_two, Matrix.cons_val_one,
          Matrix.cons_val_zero, Units.val_mk0] at this
        exact mul_left_cancel₀ h2 (this.trans (mul_one _).symm)
      have hd3 : points K K u 3 3 = 1 := by
        have hdu := (det_of_upper (points K K u).val hu_up).symm.trans (points K K u).prop
        simpa [hd0, hd1, hd2] using hdu
      intro i; fin_cases i <;> assumption
    let upath := upperUniPath K (points K K u)
    let p : (group K).Point K[X] := base K[X] t * (points K K[X]).symm upath
    have hp_at (s : K) : points K K (Point.extend (atScalar K s) p) =
        points K K t * Matrix.SpecialLinearGroup.map (atScalar K s).toRingHom upath := by
      have h1' : Point.extend (atScalar K s) p =
          t * Point.extend (atScalar K s) ((points K K[X]).symm upath) := by
        rw [map_mul, extend_base]; rfl
      rw [h1', map_mul]
      congr 1
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change (atScalar K s) (((points K K[X]).symm upath).eval (entry K i j)) = _
      rw [points_symm_eval]; rfl
    have hp_mem (s : K) : Point.extend (atScalar K s) p ∈ upperSubgroup K := by
      change IsUpper K (points K K (Point.extend (atScalar K s) p))
      rw [hp_at s]
      refine isUpper_mul K (torus_le_upper K htT) fun i j hji => ?_
      change (atScalar K s) (upath i j) = 0
      have hne : i ≠ j := ne_of_gt hji
      have hnlt : ¬ i < j := not_lt_of_gt hji
      simp [upath, upperUniPath, hne, hnlt]
    have hp0 : Point.extend (atScalar K (0 : K)) p = t := by
      apply (points K K).injective
      rw [hp_at]
      have h1u : Matrix.SpecialLinearGroup.map (atScalar K (0 : K)).toRingHom upath = 1 := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        change (atScalar K (0 : K)) (upath i j) = (1 : Matrix (Fin 4) (Fin 4) K) i j
        rw [atScalar_apply]
        simp only [upath, upperUniPath, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
          eval_add, Matrix.one_apply]
        split_ifs <;> simp
      rw [h1u, mul_one]
    have hp1 : Point.extend (atScalar K (1 : K)) p = g := by
      apply (points K K).injective
      rw [hp_at]
      have h1u : Matrix.SpecialLinearGroup.map (atScalar K (1 : K)).toRingHom upath = points K K u := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        change (atScalar K (1 : K)) (upath i j) = points K K u i j
        rw [atScalar_apply]
        simp only [upath, upperUniPath, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, eval_add]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [ne_of_lt hij, hij]
        · simp [hu_diag i]
        · simp [ne_of_gt hji, not_lt_of_gt hji, hu_up i j hji]
      rw [h1u, ← map_mul, mul_inv_cancel_left]
    obtain ⟨f, hf, hfg, hfu⟩ := hU g hn
    obtain ⟨w, hw, hwt, hwv⟩ := hV t htV
    obtain ⟨r, hr⟩ := group_path_regular K hf p
    obtain ⟨q, hq⟩ := group_path_regular K hw p
    have hz : r * q = 0 := by
      apply Polynomial.funext
      intro s
      rw [eval_mul, eval_zero, ← hr, ← hq]
      rcases cover (hp_mem s) with h | h
      · rw [hfu _ h, zero_mul]
      · rw [hwv _ h, mul_zero]
    rcases mul_eq_zero.mp hz with h | h
    · exact hfg (by rw [← hp1, hr, h, eval_zero])
    · exact hwt (by rw [← hp0, hq, h, eval_zero])
  refine ⟨⟨1, (upperSubgroup K).one_mem⟩, fun U V hU hV cover disj => ?_⟩
  by_cases h : (1 : (group K).Point K) ∈ V
  · right
    apply side V U hV hU (by rw [Set.union_comm]; exact cover)
      (by rw [Set.inter_assoc, Set.inter_comm V U, ← Set.inter_assoc]; exact disj)
    intro h'
    have he : (1 : (group K).Point K) ∈ (upperSubgroup K : Set _) ∩ U ∩ V :=
      ⟨⟨(upperSubgroup K).one_mem, h'⟩, h⟩
    exact Set.notMem_empty _ (disj ▸ he)
  · exact Or.inl (side U V hU hV cover disj h)

end
end CharTwo.G2SL4.SL4

