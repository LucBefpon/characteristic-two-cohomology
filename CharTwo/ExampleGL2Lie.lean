import CharTwo.ExampleGL2Morphisms
import CharTwo.SymbolSLDifferential
import CharTwo.VertexMatrixConeJets
import CharTwo.TangentPoints

/-!
# The Lie algebra gl₂, its polynomial differential, and restricted square

Over any characteristic-two field `K`, the four matrix entry jets `h₁, u, v, h₂`
freely generate `(GL2.group K).Q`, the Lie algebra is `Matrix (Fin 2) (Fin 2) K`
with restricted square equal to matrix squaring, and the polynomial differential is
`d h₁ = h₁² + uv`, `d h₂ = h₂² + uv`, `d u = (h₁ + h₂) u`, `d v = (h₁ + h₂) v`.
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.DualTest MvPolynomial Symbol Symbol.Jets
variable (K : Type) [Field K]
variable {R : Type} [CommRing R] [Algebra K R]

attribute [local instance] finite_type

def δ₁ : Coord K := a K - 1
def δ₂ : Coord K := e K - 1

theorem δ₁_mem : δ₁ K ∈ (group K).m := by
  rw [(group K).mem_m, δ₁, map_sub, map_one, counit_entry]; simp

theorem δ₂_mem : δ₂ K ∈ (group K).m := by
  rw [(group K).mem_m, δ₂, map_sub, map_one, counit_entry]; simp

theorem b_mem : b K ∈ (group K).m := by
  rw [(group K).mem_m, counit_entry]; simp

theorem c_mem : c K ∈ (group K).m := by
  rw [(group K).mem_m, counit_entry]; simp

theorem det_sub_one_mem : det K - 1 ∈ (group K).m := by
  rw [(group K).mem_m, map_sub, counit_det, map_one, sub_self]

theorem detInv_sub_one_mem : detInv K - 1 ∈ (group K).m := by
  rw [(group K).mem_m, map_sub, counit_detInv, map_one, sub_self]

theorem toSL_pull_entry (i j : Fin 2) :
    (toSL K).pull (entry K i j) = SL2.entry K i j := by
  have h := congrArg (fun M : Mat (SL2.Coord K) => M.val i j)
    (toSL_point K (SL2.group K).generic)
  rw [points_entry] at h
  exact h

private theorem order_one {x : Coord K} (hx : x ∈ (group K).m) : x ∈ (group K).m ^ 1 := by
  rwa [pow_one]

def tangentMatrix (y : Fin 4 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![y 0, y 1; y 2, y 3]

private theorem dual_det_inv (y : Fin 4 → R) :
    let f := algebraMap R (Trunc R 2)
    let ε := epsilon R
    (1 - ε * f (y 0 + y 3)) *
      ((1 + ε * f (y 0)) * (1 + ε * f (y 3)) - (ε * f (y 1)) * (ε * f (y 2))) = 1 := by
  intro f ε
  have hε : ε * ε = 0 := epsilon_square R
  have hmul : (1 + ε * f (y 0)) * (1 + ε * f (y 3)) - (ε * f (y 1)) * (ε * f (y 2)) =
      1 + ε * f (y 0 + y 3) := by
    rw [map_add]
    calc
      (1 + ε * f (y 0)) * (1 + ε * f (y 3)) - (ε * f (y 1)) * (ε * f (y 2))
          = 1 + ε * (f (y 0) + f (y 3)) + (ε * ε) * (f (y 0) * f (y 3) - f (y 1) * f (y 2)) := by
        ring
      _ = 1 + ε * (f (y 0) + f (y 3)) := by rw [hε, zero_mul, add_zero]
  rw [hmul]
  calc
    (1 - ε * f (y 0 + y 3)) * (1 + ε * f (y 0 + y 3))
        = 1 - (ε * ε) * (f (y 0 + y 3) * f (y 0 + y 3)) := by ring
    _ = 1 := by rw [hε, zero_mul, sub_zero]

def dual (y : Fin 4 → R) : Mat (Trunc R 2) :=
  let f := algebraMap R (Trunc R 2)
  let ε := epsilon R
  mkMat (1 + ε * f (y 0)) (ε * f (y 1)) (ε * f (y 2)) (1 + ε * f (y 3))
    (1 - ε * f (y 0 + y 3)) (dual_det_inv y)

private theorem dual_val_eq (y : Fin 4 → R) :
    (dual y).val = identityPlus (tangentMatrix y) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [dual, mkMat_val, identityPlus, tangentMatrix]

def dualPoint (y : Fin 4 → R) : (group K).Point (Trunc R 2) :=
  ⟨evaluate K (dual y)⟩

theorem dual_origin (y : Fin 4 → R) : Point.extend (origin K R) (dualPoint K y) = 1 := by
  apply (points K R).injective
  rw [map_one]
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [points_entry, Point.extend_eval]
  change origin K R (evaluate K (dual y) (entry K i j)) = (1 : Matrix (Fin 2) (Fin 2) R) i j
  rw [eval_entry, dual_val_eq]
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j)
    (origin_identityPlus (K := K) (tangentMatrix y))

variable [CharP K 2]
attribute [local instance] coord_char

abbrev h₁ := (group K).linearJet (a K)
abbrev u := (group K).linearJet (b K)
abbrev v := (group K).linearJet (c K)
abbrev h₂ := (group K).linearJet (e K)
abbrev w := h₁ K + h₂ K

theorem jet_detInv : (group K).linearJet (detInv K) = h₁ K + h₂ K := by
  have hj := congrArg (group K).linearJet (detInv_mul_det_coord K)
  rw [linearJet_product, counit_detInv, counit_det, one_smul, one_smul, linearJet_one,
    det, map_sub, linearJet_product, linearJet_product] at hj
  simp only [counit_entry, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_smul, zero_smul, add_zero, sub_zero] at hj
  -- Now hj : (h₂ K + h₁ K) + linearJet (detInv K) = 0
  have h0 : (h₁ K + h₂ K) + (group K).linearJet (detInv K) = 0 := by
    rw [add_comm (h₁ K)]; exact hj
  calc
    (group K).linearJet (detInv K)
        = (h₁ K + h₂ K) + ((h₁ K + h₂ K) + (group K).linearJet (detInv K)) := by
      rw [← add_assoc, twice K, zero_add]
    _ = h₁ K + h₂ K := by rw [h0, add_zero]

theorem jet_ext {p q : (group K).Q →ₐ[K] R}
    (h0 : p (h₁ K) = q (h₁ K)) (h1 : p (u K) = q (u K))
    (h2 : p (v K) = q (v K)) (h3 : p (h₂ K) = q (h₂ K)) : p = q := by
  have he (i j : Fin 2) : p ((group K).linearJet (entry K i j)) =
      q ((group K).linearJet (entry K i j)) := by
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have ht : p ((group K).linearJet (detInv K)) = q ((group K).linearJet (detInv K)) := by
    rw [jet_detInv, map_add, map_add, h0, h3]
  apply (group K).vector_injective
  apply LinearMap.ext
  intro z
  rw [vector_apply, vector_apply]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) z
  induction f using MvPolynomial.induction_on with
  | C r => rw [C_eq_algebraMap, AlgHom.commutes, linearJet_scalar, map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    have hi : p ((group K).linearJet (quotient K (X i))) =
        q ((group K).linearJet (quotient K (X i))) := by
      rcases i with ⟨i, j⟩ | ⟨⟩
      · exact he i j
      · exact ht
    change p ((group K).linearJet (quotient K _)) = q ((group K).linearJet (quotient K _))
    rw [map_mul, linearJet_product, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hi]
    exact congrArg (fun y => _ + _ • y) hf

def atMatrix (y : Fin 4 → R) : (group K).Q →ₐ[K] R :=
  (group K).ofVector ((DualTest.slope K R).comp (dualPoint K y).eval.toLinearMap)

theorem atMatrix_entry (y : Fin 4 → R) (i j : Fin 2) :
    atMatrix K y ((group K).linearJet (entry K i j)) = tangentMatrix y i j := by
  have hder := slope_derives (dualPoint K y)
  rw [dual_origin] at hder
  rw [← vector_apply, atMatrix, vector_ofVector _ hder]
  change DualTest.slope K R (evaluate K (dual y) (entry K i j)) = _
  rw [eval_entry, dual_val_eq]
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j)
    (slope_identityPlus (K := K) (tangentMatrix y))

theorem atMatrix_h₁ (y : Fin 4 → R) : atMatrix K y (h₁ K) = y 0 := atMatrix_entry K y 0 0
theorem atMatrix_u (y : Fin 4 → R) : atMatrix K y (u K) = y 1 := atMatrix_entry K y 0 1
theorem atMatrix_v (y : Fin 4 → R) : atMatrix K y (v K) = y 2 := atMatrix_entry K y 1 0
theorem atMatrix_h₂ (y : Fin 4 → R) : atMatrix K y (h₂ K) = y 3 := atMatrix_entry K y 1 1

def readMatrix (p : (group K).Q →ₐ[K] R) : Fin 4 → R :=
  ![p (h₁ K), p (u K), p (v K), p (h₂ K)]

def tangent (R : Type) [CommRing R] [Algebra K R] :
    ((group K).Q →ₐ[K] R) ≃ (Fin 4 → R) where
  toFun := readMatrix K
  invFun := atMatrix K
  left_inv p := jet_ext K (atMatrix_h₁ _ _) (atMatrix_u _ _) (atMatrix_v _ _) (atMatrix_h₂ _ _)
  right_inv y := by
    funext i
    fin_cases i
    · exact atMatrix_h₁ K y
    · exact atMatrix_u K y
    · exact atMatrix_v K y
    · exact atMatrix_h₂ K y

abbrev P4 := MvPolynomial (Fin 4) K

def tangentMap : P4 K →ₐ[K] (group K).Q := aeval ![h₁ K, u K, v K, h₂ K]

theorem tangentMap_h₁ : tangentMap K (X 0) = h₁ K := aeval_X ![h₁ K, u K, v K, h₂ K] 0
theorem tangentMap_u : tangentMap K (X 1) = u K := aeval_X ![h₁ K, u K, v K, h₂ K] 1
theorem tangentMap_v : tangentMap K (X 2) = v K := aeval_X ![h₁ K, u K, v K, h₂ K] 2
theorem tangentMap_h₂ : tangentMap K (X 3) = h₂ K := aeval_X ![h₁ K, u K, v K, h₂ K] 3

def cotangent : P4 K ≃ₐ[K] (group K).Q :=
  AlgEquiv.ofAlgHom (tangentMap K) (atMatrix K (X : Fin 4 → P4 K)) (by
    apply jet_ext K
    · rw [AlgHom.comp_apply, atMatrix_h₁, tangentMap_h₁, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, atMatrix_u, tangentMap_u, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, atMatrix_v, tangentMap_v, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, atMatrix_h₂, tangentMap_h₂, AlgHom.id_apply]) (by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    fin_cases i
    · exact (congrArg _ (tangentMap_h₁ K)).trans (atMatrix_h₁ _ _)
    · exact (congrArg _ (tangentMap_u K)).trans (atMatrix_u _ _)
    · exact (congrArg _ (tangentMap_v K)).trans (atMatrix_v _ _)
    · exact (congrArg _ (tangentMap_h₂ K)).trans (atMatrix_h₂ _ _))

/-! ### Polynomial differential via `inversion_d` -/

abbrev init {n : ℕ} (x : Coord K) (hx : x ∈ (group K).m ^ n) :=
  (group K).initial (reductive K).smooth x hx

private theorem init_mod {n : ℕ} {x y : Coord K} {hx : x ∈ (group K).m ^ n}
    {hy : y ∈ (group K).m ^ n} (he : x - y ∈ (group K).m ^ (n + 1)) :
    init K x hx = init K y hy :=
  congrArg ((group K).adicIso (reductive K).smooth)
    ((term_eq_iff (adic (group K).m) hx hy).mpr he)

private theorem init_add {n : ℕ} {x y : Coord K} (hx : x ∈ (group K).m ^ n)
    (hy : y ∈ (group K).m ^ n) :
    init K (x + y) (add_mem hx hy) = init K x hx + init K y hy :=
  (congrArg ((group K).adicIso (reductive K).smooth)
    (term_add (adic (group K).m) hx hy).symm).trans (map_add _ _ _)

private theorem init_mul {n m : ℕ} {x y : Coord K} (hx : x ∈ (group K).m ^ n)
    (hy : y ∈ (group K).m ^ m) :
    init K (x * y) (mul_pow_mem hx hy) = init K x hx * init K y hy :=
  (group K).initial_mul (reductive K).smooth hx hy

private theorem jet_initial {z : Coord K} (hz : z ∈ (group K).m ^ 1) :
    init K z hz = (group K).linearJet z :=
  (congrArg ((group K).adicIso (reductive K).smooth)
    ((group K).linearSymbol_mem hz).symm).trans ((group K).adicIso_linearSymbol _ _)

private theorem det_sub_one_eq :
    det K - 1 = (δ₁ K + δ₂ K) + (δ₁ K * δ₂ K + b K * c K) := by
  have h1 : a K = δ₁ K + 1 := by simp [δ₁]
  have h2 : e K = δ₂ K + 1 := by simp [δ₂]
  rw [det, CharTwo.sub_eq_add, CharTwo.sub_eq_add, h1, h2]
  have htwo : (1 : Coord K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  calc
    (δ₁ K + 1) * (δ₂ K + 1) + b K * c K + 1
        = (δ₁ K + δ₂ K) + (δ₁ K * δ₂ K + b K * c K) + (1 + 1) := by ring
    _ = (δ₁ K + δ₂ K) + (δ₁ K * δ₂ K + b K * c K) := by rw [htwo, add_zero]

private theorem d_off_aux (x : Coord K) (hx : x ∈ (group K).m)
    (hσ : (group K).σ x = detInv K * x) :
    (group K).polyD.d ((group K).linearJet x) = (h₁ K + h₂ K) * (group K).linearJet x := by
  have hx1 := order_one K hx
  have hd1 := order_one K (δ₁_mem K)
  have hd2 := order_one K (δ₂_mem K)
  have h12 : δ₁ K + δ₂ K ∈ (group K).m ^ 1 := add_mem hd1 hd2
  have hprod : (δ₁ K + δ₂ K) * x ∈ (group K).m ^ 2 := mul_pow_mem h12 hx1
  have hmod : (x + (group K).σ x) - (δ₁ K + δ₂ K) * x ∈ (group K).m ^ 3 := by
    have hdiff : x + (group K).σ x = detInv K * (det K - 1) * x := by
      rw [hσ, CharTwo.sub_eq_add]
      calc
        x + detInv K * x = (detInv K * det K) * x + detInv K * x := by
          rw [detInv_mul_det_coord, one_mul]
        _ = detInv K * (det K + 1) * x := by ring
    have heq : (x + (group K).σ x) - (δ₁ K + δ₂ K) * x =
        (detInv K - 1) * ((det K - 1) * x) + (δ₁ K * δ₂ K + b K * c K) * x := by
      rw [hdiff, CharTwo.sub_eq_add]
      have hdet := det_sub_one_eq K
      have hsum : (det K - 1) + (δ₁ K + δ₂ K) = δ₁ K * δ₂ K + b K * c K := by
        rw [hdet]
        calc
          δ₁ K + δ₂ K + (δ₁ K * δ₂ K + b K * c K) + (δ₁ K + δ₂ K)
              = ((δ₁ K + δ₂ K) + (δ₁ K + δ₂ K)) + (δ₁ K * δ₂ K + b K * c K) := by ring
          _ = δ₁ K * δ₂ K + b K * c K := by rw [CharTwo.add_self_eq_zero, zero_add]
      calc
        detInv K * (det K - 1) * x + (δ₁ K + δ₂ K) * x
            = (detInv K - 1) * ((det K - 1) * x) + ((det K - 1) + (δ₁ K + δ₂ K)) * x := by ring
        _ = (detInv K - 1) * ((det K - 1) * x) + (δ₁ K * δ₂ K + b K * c K) * x := by rw [hsum]
    rw [heq]
    refine add_mem ?_ ?_
    · have h1 := mul_pow_mem (order_one K (detInv_sub_one_mem K))
        (mul_pow_mem (order_one K (det_sub_one_mem K)) hx1)
      simpa using h1
    · have h2 := mul_pow_mem (add_mem (mul_pow_mem hd1 hd2)
        (mul_pow_mem (order_one K (b_mem K)) (order_one K (c_mem K)))) hx1
      simpa using h2
  rw [← jet_initial K hx1, (group K).inversion_d (reductive K).smooth hx1]
  refine (init_mod K (hy := hprod) hmod).trans ?_
  rw [init_mul K h12 hx1, init_add K hd1 hd2, jet_initial K hd1, jet_initial K hd2,
    jet_initial K hx1, δ₁, δ₂, map_sub, map_sub, linearJet_one, sub_zero, sub_zero]

theorem d_u : (group K).polyD.d (u K) = (h₁ K + h₂ K) * u K :=
  d_off_aux K (b K) (b_mem K) (σ_entries K).2.1

theorem d_v : (group K).polyD.d (v K) = (h₁ K + h₂ K) * v K :=
  d_off_aux K (c K) (c_mem K) (σ_entries K).2.2.1

theorem d_h₁ : (group K).polyD.d (h₁ K) = h₁ K ^ 2 + u K * v K := by
  have hd1 := order_one K (δ₁_mem K)
  have hd2 := order_one K (δ₂_mem K)
  have hb1 := order_one K (b_mem K)
  have hc1 := order_one K (c_mem K)
  have htarget : δ₁ K * δ₁ K + b K * c K ∈ (group K).m ^ 2 :=
    add_mem (mul_pow_mem hd1 hd1) (mul_pow_mem hb1 hc1)
  have hmod : (δ₁ K + (group K).σ (δ₁ K)) - (δ₁ K * δ₁ K + b K * c K) ∈ (group K).m ^ 3 := by
    have htr : δ₁ K + (group K).σ (δ₁ K) = detInv K * (δ₁ K * δ₁ K * e K + a K * (b K * c K)) := by
      have hsub1 : δ₁ K = a K + 1 := by rw [δ₁, CharTwo.sub_eq_add]
      have hsq : a K * a K + 1 = δ₁ K * δ₁ K := by
        rw [hsub1, ← pow_two, ← pow_two, CharTwo.add_sq, one_pow]
      have hσ1 : (group K).σ (δ₁ K) = detInv K * e K + 1 := by
        rw [hsub1, map_add, map_one, (σ_entries K).1]
      calc
        δ₁ K + (group K).σ (δ₁ K) = (a K + 1) + (detInv K * e K + 1) := by rw [hσ1, hsub1]
        _ = (a K + detInv K * e K) + (1 + 1) := by ring
        _ = a K + detInv K * e K := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (detInv K * det K) * a K + detInv K * e K := by rw [detInv_mul_det_coord, one_mul]
        _ = detInv K * (a K * det K + e K) := by ring
        _ = detInv K * ((a K * a K + 1) * e K + a K * (b K * c K)) := by
          rw [det, CharTwo.sub_eq_add]; ring
        _ = detInv K * (δ₁ K * δ₁ K * e K + a K * (b K * c K)) := by rw [hsq]
    have heq : (δ₁ K + (group K).σ (δ₁ K)) - (δ₁ K * δ₁ K + b K * c K) =
        (detInv K - 1) * (δ₁ K * δ₁ K * e K + a K * (b K * c K)) +
          (δ₁ K * δ₁ K * δ₂ K + δ₁ K * (b K * c K)) := by
      rw [htr, CharTwo.sub_eq_add, CharTwo.sub_eq_add (detInv K) 1]
      have h1 : a K = δ₁ K + 1 := by simp [δ₁]
      have h2 : e K = δ₂ K + 1 := by simp [δ₂]
      conv_lhs => rw [show detInv K * (δ₁ K * δ₁ K * e K + a K * (b K * c K)) =
        (detInv K + 1) * (δ₁ K * δ₁ K * e K + a K * (b K * c K)) +
          (δ₁ K * δ₁ K * e K + a K * (b K * c K)) from by
        have := CharTwo.add_self_eq_zero (δ₁ K * δ₁ K * e K + a K * (b K * c K))
        calc _ = detInv K * (δ₁ K * δ₁ K * e K + a K * (b K * c K)) + 0 := (add_zero _).symm
          _ = detInv K * (δ₁ K * δ₁ K * e K + a K * (b K * c K)) +
                ((δ₁ K * δ₁ K * e K + a K * (b K * c K)) +
                 (δ₁ K * δ₁ K * e K + a K * (b K * c K))) := by rw [this]
          _ = _ := by ring]
      rw [add_assoc]
      congr 1
      rw [h1, h2]
      calc
        δ₁ K * δ₁ K * (δ₂ K + 1) + (δ₁ K + 1) * (b K * c K) + (δ₁ K * δ₁ K + b K * c K)
            = δ₁ K * δ₁ K * δ₂ K + δ₁ K * (b K * c K) +
              ((δ₁ K * δ₁ K + δ₁ K * δ₁ K) + (b K * c K + b K * c K)) := by ring
        _ = δ₁ K * δ₁ K * δ₂ K + δ₁ K * (b K * c K) := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
    rw [heq]
    refine add_mem ?_ (add_mem ?_ ?_)
    · have h2 : δ₁ K * δ₁ K * e K + a K * (b K * c K) ∈ (group K).m ^ 2 :=
        add_mem (Ideal.mul_mem_right _ _ (mul_pow_mem hd1 hd1))
          (Ideal.mul_mem_left _ _ (mul_pow_mem hb1 hc1))
      simpa using mul_pow_mem (order_one K (detInv_sub_one_mem K)) h2
    · simpa using mul_pow_mem (mul_pow_mem hd1 hd1) hd2
    · simpa using mul_pow_mem hd1 (mul_pow_mem hb1 hc1)
  have hh1 : init K (δ₁ K) hd1 = h₁ K := by
    rw [jet_initial, δ₁, map_sub, linearJet_one, sub_zero]
  rw [← hh1, (group K).inversion_d (reductive K).smooth hd1]
  refine (init_mod K (hy := htarget) hmod).trans ?_
  rw [init_add K (mul_pow_mem hd1 hd1) (mul_pow_mem hb1 hc1),
    init_mul K hd1 hd1, init_mul K hb1 hc1, hh1, jet_initial K hb1, jet_initial K hc1, pow_two]

theorem d_h₂ : (group K).polyD.d (h₂ K) = h₂ K ^ 2 + u K * v K := by
  have hd1 := order_one K (δ₁_mem K)
  have hd2 := order_one K (δ₂_mem K)
  have hb1 := order_one K (b_mem K)
  have hc1 := order_one K (c_mem K)
  have htarget : δ₂ K * δ₂ K + b K * c K ∈ (group K).m ^ 2 :=
    add_mem (mul_pow_mem hd2 hd2) (mul_pow_mem hb1 hc1)
  have hmod : (δ₂ K + (group K).σ (δ₂ K)) - (δ₂ K * δ₂ K + b K * c K) ∈ (group K).m ^ 3 := by
    have htr : δ₂ K + (group K).σ (δ₂ K) = detInv K * (δ₂ K * δ₂ K * a K + e K * (b K * c K)) := by
      have hsub2 : δ₂ K = e K + 1 := by rw [δ₂, CharTwo.sub_eq_add]
      have hsq : e K * e K + 1 = δ₂ K * δ₂ K := by
        rw [hsub2, ← pow_two, ← pow_two, CharTwo.add_sq, one_pow]
      have hσ2 : (group K).σ (δ₂ K) = detInv K * a K + 1 := by
        rw [hsub2, map_add, map_one, (σ_entries K).2.2.2]
      calc
        δ₂ K + (group K).σ (δ₂ K) = (e K + 1) + (detInv K * a K + 1) := by rw [hσ2, hsub2]
        _ = (e K + detInv K * a K) + (1 + 1) := by ring
        _ = e K + detInv K * a K := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (detInv K * det K) * e K + detInv K * a K := by rw [detInv_mul_det_coord, one_mul]
        _ = detInv K * (e K * det K + a K) := by ring
        _ = detInv K * ((e K * e K + 1) * a K + e K * (b K * c K)) := by
          rw [det, CharTwo.sub_eq_add]; ring
        _ = detInv K * (δ₂ K * δ₂ K * a K + e K * (b K * c K)) := by rw [hsq]
    have heq : (δ₂ K + (group K).σ (δ₂ K)) - (δ₂ K * δ₂ K + b K * c K) =
        (detInv K - 1) * (δ₂ K * δ₂ K * a K + e K * (b K * c K)) +
          (δ₂ K * δ₂ K * δ₁ K + δ₂ K * (b K * c K)) := by
      rw [htr, CharTwo.sub_eq_add, CharTwo.sub_eq_add (detInv K) 1]
      have h1 : a K = δ₁ K + 1 := by simp [δ₁]
      have h2 : e K = δ₂ K + 1 := by simp [δ₂]
      conv_lhs => rw [show detInv K * (δ₂ K * δ₂ K * a K + e K * (b K * c K)) =
        (detInv K + 1) * (δ₂ K * δ₂ K * a K + e K * (b K * c K)) +
          (δ₂ K * δ₂ K * a K + e K * (b K * c K)) from by
        have := CharTwo.add_self_eq_zero (δ₂ K * δ₂ K * a K + e K * (b K * c K))
        calc _ = detInv K * (δ₂ K * δ₂ K * a K + e K * (b K * c K)) + 0 := (add_zero _).symm
          _ = detInv K * (δ₂ K * δ₂ K * a K + e K * (b K * c K)) +
                ((δ₂ K * δ₂ K * a K + e K * (b K * c K)) +
                 (δ₂ K * δ₂ K * a K + e K * (b K * c K))) := by rw [this]
          _ = _ := by ring]
      rw [add_assoc]
      congr 1
      rw [h1, h2]
      calc
        δ₂ K * δ₂ K * (δ₁ K + 1) + (δ₂ K + 1) * (b K * c K) + (δ₂ K * δ₂ K + b K * c K)
            = δ₂ K * δ₂ K * δ₁ K + δ₂ K * (b K * c K) +
              ((δ₂ K * δ₂ K + δ₂ K * δ₂ K) + (b K * c K + b K * c K)) := by ring
        _ = δ₂ K * δ₂ K * δ₁ K + δ₂ K * (b K * c K) := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
    rw [heq]
    refine add_mem ?_ (add_mem ?_ ?_)
    · have h2 : δ₂ K * δ₂ K * a K + e K * (b K * c K) ∈ (group K).m ^ 2 :=
        add_mem (Ideal.mul_mem_right _ _ (mul_pow_mem hd2 hd2))
          (Ideal.mul_mem_left _ _ (mul_pow_mem hb1 hc1))
      simpa using mul_pow_mem (order_one K (detInv_sub_one_mem K)) h2
    · simpa using mul_pow_mem (mul_pow_mem hd2 hd2) hd1
    · simpa using mul_pow_mem hd2 (mul_pow_mem hb1 hc1)
  have hh2 : init K (δ₂ K) hd2 = h₂ K := by
    rw [jet_initial, δ₂, map_sub, linearJet_one, sub_zero]
  rw [← hh2, (group K).inversion_d (reductive K).smooth hd2]
  refine (init_mod K (hy := htarget) hmod).trans ?_
  rw [init_add K (mul_pow_mem hd2 hd2) (mul_pow_mem hb1 hc1),
    init_mul K hd2 hd2, init_mul K hb1 hc1, hh2, jet_initial K hb1, jet_initial K hc1, pow_two]

theorem d_w : (group K).polyD.d (w K) = w K ^ 2 := by
  rw [w, map_add, d_h₁, d_h₂, AffineGroup.add_sq K]
  calc
    h₁ K ^ 2 + u K * v K + (h₂ K ^ 2 + u K * v K)
        = (h₁ K ^ 2 + h₂ K ^ 2) + (u K * v K + u K * v K) := by ring
    _ = h₁ K ^ 2 + h₂ K ^ 2 := by rw [twice K, add_zero]

/-! ### The Lie algebra `gl₂` as `2 × 2` matrices with restricted square = matrix square -/

def lieMap : (group K).lie →ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun x := Matrix.of fun i j => x.val.lin (entry K i j)
  map_add' _ _ := Matrix.ext fun _ _ => rfl
  map_smul' _ _ := Matrix.ext fun _ _ => rfl

theorem at_jet (x : (group K).lie) (f : Coord K) :
    (group K).model.atVector x ((group K).linearJet f) = x.val.lin f :=
  (group K).model.atVector_linear _ _

theorem lieMap_injective : Function.Injective (lieMap K) := by
  intro x y h
  have hent (i j : Fin 2) : x.val.lin (entry K i j) = y.val.lin (entry K i j) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) h
  have he : (group K).model.atVector x = (group K).model.atVector y :=
    jet_ext K ((at_jet K x _).trans ((hent 0 0).trans (at_jet K y _).symm))
      ((at_jet K x _).trans ((hent 0 1).trans (at_jet K y _).symm))
      ((at_jet K x _).trans ((hent 1 0).trans (at_jet K y _).symm))
      ((at_jet K x _).trans ((hent 1 1).trans (at_jet K y _).symm))
  apply Subtype.ext
  apply Dual.ext
  intro z
  rw [← at_jet, ← at_jet, he]

theorem lieMap_surjective : Function.Surjective (lieMap K) := by
  intro M
  let y : Fin 4 → K := ![M 0 0, M 0 1, M 1 0, M 1 1]
  let p := atMatrix K y
  let x : (group K).lie := ⟨Dual.ofLin (group K) ((group K).vector p),
    (group K).vector_derives p⟩
  refine ⟨x, Matrix.ext fun i j => ?_⟩
  change atMatrix K y ((group K).linearJet (entry K i j)) = M i j
  rw [atMatrix_entry]
  fin_cases i <;> fin_cases j <;> rfl

def lie : (group K).lie ≃ₗ[K] Matrix (Fin 2) (Fin 2) K :=
  LinearEquiv.ofBijective (lieMap K) ⟨lieMap_injective K, lieMap_surjective K⟩

theorem lie_apply (x : (group K).lie) (i j : Fin 2) :
    lie K x i j = x.val.lin (entry K i j) := rfl

theorem dimension : Module.finrank K (group K).lie = 4 := by
  rw [(lie K).finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

/-- Restricted squaring on `gl₂` is literally matrix squaring. -/
theorem lie_square (x : (group K).lie) : lie K ((group K).rsq x) = (lie K x) ^ 2 := by
  have hv (f : Coord K) :
      ((group K).rsq x).val.lin f =
        (group K).model.atVector x ((group K).polyD.d ((group K).linearJet f)) :=
    ((group K).polynomial_d ((group K).jetCovector f) x).symm
  apply Matrix.ext
  intro i j
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, lie_apply, hv]
  fin_cases i <;> fin_cases j
  · simp only [Fin.mk_zero, Fin.isValue, lie_apply]
    change (group K).model.atVector x ((group K).polyD.d (h₁ K)) =
      x.val.lin (a K) * x.val.lin (a K) + x.val.lin (b K) * x.val.lin (c K)
    rw [d_h₁, map_add, map_pow, map_mul, h₁, u, v, at_jet, at_jet, at_jet, pow_two]
  · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, lie_apply]
    change (group K).model.atVector x ((group K).polyD.d (u K)) =
      x.val.lin (a K) * x.val.lin (b K) + x.val.lin (b K) * x.val.lin (e K)
    rw [d_u, map_mul, map_add, h₁, h₂, u, at_jet, at_jet, at_jet]
    ring
  · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, lie_apply]
    change (group K).model.atVector x ((group K).polyD.d (v K)) =
      x.val.lin (c K) * x.val.lin (a K) + x.val.lin (e K) * x.val.lin (c K)
    rw [d_v, map_mul, map_add, h₁, h₂, v, at_jet, at_jet, at_jet]
    ring
  · simp only [Fin.mk_one, Fin.isValue, lie_apply]
    change (group K).model.atVector x ((group K).polyD.d (h₂ K)) =
      x.val.lin (c K) * x.val.lin (b K) + x.val.lin (e K) * x.val.lin (e K)
    rw [d_h₂, map_add, map_pow, map_mul, h₂, u, v, at_jet, at_jet, at_jet, pow_two]
    ring

/-! ### Pullback of coordinate jets along `SL₂ → GL₂` -/

theorem toSL_pullQ_h₁ : (toSL K).pullQ (h₁ K) = SL2.h K := by
  rw [h₁, AffineGroup.Hom.pullQ_linearJet, toSL_pull_entry]

theorem toSL_pullQ_u : (toSL K).pullQ (u K) = SL2.u K := by
  rw [u, AffineGroup.Hom.pullQ_linearJet, toSL_pull_entry]

theorem toSL_pullQ_v : (toSL K).pullQ (v K) = SL2.v K := by
  rw [v, AffineGroup.Hom.pullQ_linearJet, toSL_pull_entry]

theorem toSL_pullQ_h₂ : (toSL K).pullQ (h₂ K) = SL2.h K := by
  rw [h₂, AffineGroup.Hom.pullQ_linearJet, toSL_pull_entry, SL2.jet_e]

theorem toSL_pullQ_w : (toSL K).pullQ (w K) = 0 := by
  rw [w, map_add, toSL_pullQ_h₁, toSL_pullQ_h₂, twice K]

end
end CharTwo.GL2
