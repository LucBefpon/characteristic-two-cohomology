import CharTwo.ExampleSp4Coordinates

/-!
# Symplectic transvections, polynomial paths, and geometric connectedness of `Sp₄`

Over any field `L`, every element of `Sp₄(L)` is a product of symplectic
transvections `transvec u c`. Since each `transvec u c` is joined to `1` by the
polynomial path `t ↦ transvec u (t * c)` in `Sp₄(L[X])`, every field point of
`Sp₄(L)` connects to the identity, proving geometric connectedness over every
infinite field extension.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open Polynomial

variable {K L R : Type} [Field K] [Field L] [CommRing R]

theorem transvec_zero (u : Fin 4 → R) : transvec u 0 = 1 := by
  apply Mat.ext
  intro a b
  rw [transvec_apply, Mat.coe_one, Matrix.one_apply, zero_mul, add_zero]

theorem transvec_add (u : Fin 4 → R) (c d : R) :
    transvec u c * transvec u d = transvec u (c + d) := by
  apply Mat.ext
  intro a b
  rw [Mat.mul_apply]
  simp only [transvec_apply, J_mulVec_apply]
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem transvec_inv (u : Fin 4 → R) (c : R) :
    (transvec u c)⁻¹ = transvec u (-c) := by
  apply inv_eq_of_mul_eq_one_right
  rw [transvec_add, add_neg_cancel, transvec_zero]

theorem sympForm_mulVec (g : Mat R) (u v : Fin 4 → R) :
    sympForm (g.val.mulVec u) (g.val.mulVec v) = sympForm u v := by
  rw [sympForm_eq_dot, sympForm_eq_dot]
  calc
    dotProduct (g.val.mulVec u) ((J R).mulVec (g.val.mulVec v))
        = dotProduct (Matrix.vecMul u g.val.transpose) ((J R).mulVec (g.val.mulVec v)) := by
            rw [Matrix.vecMul_transpose]
    _ = dotProduct u (g.val.transpose.mulVec ((J R).mulVec (g.val.mulVec v))) :=
          (Matrix.dotProduct_mulVec u g.val.transpose _).symm
    _ = dotProduct u ((g.val.transpose * J R * g.val).mulVec v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct u ((J R).mulVec v) := by rw [g.prop]

theorem conj_transvec (g : Mat R) (u : Fin 4 → R) (c : R) :
    g * transvec u c * g⁻¹ = transvec (g.val.mulVec u) c := by
  have hJg : J R * (g⁻¹).val = g.val.transpose * J R := by
    rw [Mat.coe_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_neg, J_mul_J, neg_neg,
      Matrix.one_mul]
  have hvec (b : Fin 4) :
      ((g⁻¹).val.transpose.mulVec ((J R).mulVec u)) b = ((J R).mulVec (g.val.mulVec u)) b := by
    have h1 : (g⁻¹).val.transpose * J R = J R * g.val := by
      have ht := congrArg Matrix.transpose hJg
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, J_transpose,
        Matrix.mul_neg, Matrix.neg_mul] at ht
      exact neg_inj.mp (by simpa [Matrix.mul_neg, Matrix.neg_mul] using ht)
    rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec]
  apply Mat.ext
  intro a b
  change (g.val * (transvec u c).val * (g⁻¹).val) a b = _
  let E : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j => u i * ((J R).mulVec u) j
  have hT : (transvec u c).val = 1 + c • E := rfl
  have hexp : g.val * (transvec u c).val * (g⁻¹).val = 1 + c • (g.val * E * (g⁻¹).val) := by
    rw [hT, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Mat.coe_inv, Mat.mul_inv_eq_one]
  rw [hexp, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, transvec_apply]
  congr 2
  rw [Matrix.mul_apply]
  have hrow (k : Fin 4) : (g.val * E) a k = (g.val.mulVec u a) * ((J R).mulVec u k) := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [E, Matrix.of_apply]
    ring
  simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← hvec b, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply, mul_comm]

theorem sympForm_add_right (u v w : Fin 4 → R) :
    sympForm u (v + w) = sympForm u v + sympForm u w := by
  unfold sympForm; simp only [Pi.add_apply]; ring

theorem sympForm_sub_right (u v w : Fin 4 → R) :
    sympForm u (v - w) = sympForm u v - sympForm u w := by
  unfold sympForm; simp only [Pi.sub_apply]; ring

theorem sympForm_sub_left (u v w : Fin 4 → R) :
    sympForm (u - v) w = sympForm u w - sympForm v w := by
  unfold sympForm; simp only [Pi.sub_apply]; ring

private def basisVec (L : Type) [Field L] (k : Fin 4) : Fin 4 → L := Pi.single k 1

private theorem sympForm_basis_left (k : Fin 4) (v : Fin 4 → L) :
    sympForm (basisVec L k) v =
      match k with
      | 0 => v 1
      | 1 => -v 0
      | 2 => v 3
      | 3 => -v 2 := by
  fin_cases k <;> simp [sympForm, basisVec]

private theorem sympForm_basis_right (v : Fin 4 → L) (k : Fin 4) :
    sympForm v (basisVec L k) =
      match k with
      | 0 => -v 1
      | 1 => v 0
      | 2 => -v 3
      | 3 => v 2 := by
  fin_cases k <;> simp [sympForm, basisVec]

private def genMonoid : Submonoid (Mat L) :=
  Submonoid.closure {g | ∃ (u : Fin 4 → L) (c : L), g = transvec u c}

private theorem transvec_mem_gen (u : Fin 4 → L) (c : L) :
    transvec u c ∈ genMonoid (L := L) :=
  Submonoid.subset_closure ⟨u, c, rfl⟩

private theorem inv_mem_gen {x : Mat L} (hx : x ∈ genMonoid (L := L)) :
    x⁻¹ ∈ genMonoid (L := L) := by
  refine Submonoid.closure_induction ?_ ?_ ?_ hx
  · rintro _ ⟨u, c, rfl⟩
    rw [transvec_inv]
    exact transvec_mem_gen u (-c)
  · rw [inv_one]; exact one_mem _
  · intro a b _ _ ha hb
    rw [mul_inv_rev]
    exact mul_mem hb ha

private theorem transvec_send {u v : Fin 4 → L} (h : sympForm u v ≠ 0) :
    (transvec (u - v) (sympForm u v)⁻¹).val.mulVec u = v := by
  rw [transvec_mulVec, sympForm_sub_right, sympForm_self, zero_sub, mul_neg, inv_mul_cancel₀ h]
  ext a
  simp

private theorem transvec_fix {u v : Fin 4 → L} {c : L} (h : sympForm v u = 0) :
    (transvec u c).val.mulVec v = v := by
  rw [transvec_mulVec, h, mul_zero, zero_smul, add_zero]

private theorem exists_send_e0 (x : Mat L) :
    ∃ t ∈ genMonoid (L := L), (t * x).val.mulVec (basisVec L 0) = basisVec L 0 := by
  let v : Fin 4 → L := x.val.mulVec (basisVec L 0)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrArg (x⁻¹).val.mulVec h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Mat.coe_mul, inv_mul_cancel, Mat.coe_one,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 0
    simp [basisVec] at h2
  by_cases h1 : sympForm v (basisVec L 0) ≠ 0
  · refine ⟨transvec (v - basisVec L 0) (sympForm v (basisVec L 0))⁻¹, transvec_mem_gen _ _, ?_⟩
    rw [Mat.coe_mul, ← Matrix.mulVec_mulVec]
    exact transvec_send h1
  · push Not at h1
    have hv1 : v 1 = 0 := by
      rw [sympForm_basis_right] at h1
      exact neg_eq_zero.mp h1
    have hex : ∃ w : Fin 4 → L, sympForm v w ≠ 0 ∧ sympForm w (basisVec L 0) ≠ 0 := by
      by_cases hv0 : v 0 ≠ 0
      · refine ⟨basisVec L 1, ?_, ?_⟩
        · simpa [sympForm_basis_right] using hv0
        · rw [sympForm_basis_left]; simp [basisVec]
      · push Not at hv0
        by_cases hv2 : v 2 ≠ 0
        · refine ⟨basisVec L 1 + basisVec L 3, ?_, ?_⟩
          · rw [sympForm_add_right, sympForm_basis_right, sympForm_basis_right, hv0, zero_add]
            exact hv2
          · rw [sympForm_skew, sympForm_add_right, sympForm_basis_left, sympForm_basis_left]
            simp [basisVec]
        · push Not at hv2
          have hv3 : v 3 ≠ 0 := by
            intro h3; apply hv_ne; ext i; fin_cases i <;> simp [hv0, hv1, hv2, h3]
          refine ⟨basisVec L 1 + basisVec L 2, ?_, ?_⟩
          · rw [sympForm_add_right, sympForm_basis_right, sympForm_basis_right, hv0, zero_add]
            exact neg_ne_zero.mpr hv3
          · rw [sympForm_skew, sympForm_add_right, sympForm_basis_left, sympForm_basis_left]
            simp [basisVec]
    obtain ⟨w, hvw, hw0⟩ := hex
    let t₁ := transvec (v - w) (sympForm v w)⁻¹
    let t₂ := transvec (w - basisVec L 0) (sympForm w (basisVec L 0))⁻¹
    refine ⟨t₂ * t₁, mul_mem (transvec_mem_gen _ _) (transvec_mem_gen _ _), ?_⟩
    rw [Mat.coe_mul, Mat.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change t₂.val.mulVec (t₁.val.mulVec v) = basisVec L 0
    rw [transvec_send hvw, transvec_send hw0]

private theorem exists_fix_e0_e1 (x : Mat L) (hx0 : x.val.mulVec (basisVec L 0) = basisVec L 0) :
    ∃ t ∈ genMonoid (L := L),
      (t * x).val.mulVec (basisVec L 0) = basisVec L 0 ∧
      (t * x).val.mulVec (basisVec L 1) = basisVec L 1 := by
  let v : Fin 4 → L := x.val.mulVec (basisVec L 1)
  have h01 : sympForm (basisVec L 0) (basisVec L 1) = 1 := by
    rw [sympForm_basis_left]; simp [basisVec]
  have h0v : sympForm (basisVec L 0) v = 1 := by
    have h := sympForm_mulVec x (basisVec L 0) (basisVec L 1)
    rw [hx0, h01] at h
    exact h
  by_cases hv1 : sympForm v (basisVec L 1) ≠ 0
  · let t := transvec (v - basisVec L 1) (sympForm v (basisVec L 1))⁻¹
    refine ⟨t, transvec_mem_gen _ _, ?_, ?_⟩
    · rw [Mat.coe_mul, ← Matrix.mulVec_mulVec, hx0]
      exact transvec_fix (by rw [sympForm_sub_right, h0v, h01, sub_self])
    · rw [Mat.coe_mul, ← Matrix.mulVec_mulVec]
      exact transvec_send hv1
  · push Not at hv1
    let t₁ := transvec (basisVec L 0) (1 : L)
    let v' := t₁.val.mulVec v
    have hv' : v' = v - basisVec L 0 := by
      rw [show v' = t₁.val.mulVec v from rfl, transvec_mulVec, sympForm_skew, h0v]
      ext i; simp [sub_eq_add_neg]
    have h0v' : sympForm (basisVec L 0) v' = 1 := by
      rw [hv', sympForm_sub_right, h0v, sympForm_self, sub_zero]
    have hv'1 : sympForm v' (basisVec L 1) = -1 := by
      rw [hv', sympForm_sub_left, hv1, h01, zero_sub]
    have hv'1_ne : sympForm v' (basisVec L 1) ≠ 0 := by rw [hv'1]; exact neg_ne_zero.mpr one_ne_zero
    let t₂ := transvec (v' - basisVec L 1) (sympForm v' (basisVec L 1))⁻¹
    refine ⟨t₂ * t₁, mul_mem (transvec_mem_gen _ _) (transvec_mem_gen _ _), ?_, ?_⟩
    · rw [Mat.coe_mul, Mat.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx0,
        transvec_fix (sympForm_self _)]
      exact transvec_fix (by rw [sympForm_sub_right, h0v', h01, sub_self])
    · rw [Mat.coe_mul, Mat.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact transvec_send hv'1_ne

private theorem exists_fix_e0_e1_e2 (x : Mat L)
    (hx0 : x.val.mulVec (basisVec L 0) = basisVec L 0)
    (hx1 : x.val.mulVec (basisVec L 1) = basisVec L 1) :
    ∃ t ∈ genMonoid (L := L),
      (t * x).val.mulVec (basisVec L 0) = basisVec L 0 ∧
      (t * x).val.mulVec (basisVec L 1) = basisVec L 1 ∧
      (t * x).val.mulVec (basisVec L 2) = basisVec L 2 := by
  let v : Fin 4 → L := x.val.mulVec (basisVec L 2)
  have hv0 : v 0 = 0 := by
    have h := sympForm_mulVec x (basisVec L 1) (basisVec L 2)
    rw [hx1, sympForm_basis_left, sympForm_basis_left] at h
    change -v 0 = -basisVec L 2 0 at h
    simp only [basisVec, Pi.single_apply, Fin.reduceEq, ite_false, neg_zero] at h
    exact neg_eq_zero.mp h
  have hv1 : v 1 = 0 := by
    have h := sympForm_mulVec x (basisVec L 0) (basisVec L 2)
    rw [hx0, sympForm_basis_left, sympForm_basis_left] at h
    change v 1 = basisVec L 2 1 at h
    simpa [basisVec] using h
  have hfix01 (u : Fin 4 → L) (hu0 : u 0 = 0) (hu1 : u 1 = 0) (c : L) :
      (transvec u c).val.mulVec (basisVec L 0) = basisVec L 0 ∧
      (transvec u c).val.mulVec (basisVec L 1) = basisVec L 1 :=
    ⟨transvec_fix (by rw [sympForm_basis_left]; exact hu1),
     transvec_fix (by rw [sympForm_basis_left]; simp [hu0])⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrArg (x⁻¹).val.mulVec h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Mat.coe_mul, inv_mul_cancel, Mat.coe_one,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 2
    simp [basisVec] at h2
  by_cases h2 : sympForm v (basisVec L 2) ≠ 0
  · let t := transvec (v - basisVec L 2) (sympForm v (basisVec L 2))⁻¹
    have hf := hfix01 (v - basisVec L 2) (by simp [hv0, basisVec]) (by simp [hv1, basisVec])
      (sympForm v (basisVec L 2))⁻¹
    refine ⟨t, transvec_mem_gen _ _, ?_, ?_, ?_⟩
    · rw [Mat.coe_mul, ← Matrix.mulVec_mulVec, hx0]; exact hf.1
    · rw [Mat.coe_mul, ← Matrix.mulVec_mulVec, hx1]; exact hf.2
    · rw [Mat.coe_mul, ← Matrix.mulVec_mulVec]; exact transvec_send h2
  · push Not at h2
    have hv3 : v 3 = 0 := by rw [sympForm_basis_right] at h2; exact neg_eq_zero.mp h2
    have hv2 : v 2 ≠ 0 := by
      intro h; apply hv_ne; ext i; fin_cases i <;> simp [hv0, hv1, h, hv3]
    have hv3_ne : sympForm v (basisVec L 3) ≠ 0 := by simpa [sympForm_basis_right] using hv2
    have h32_ne : sympForm (basisVec L 3) (basisVec L 2) ≠ 0 := by
      rw [sympForm_basis_left]; simp [basisVec]
    let t₁ := transvec (v - basisVec L 3) (sympForm v (basisVec L 3))⁻¹
    let t₂ := transvec (basisVec L 3 - basisVec L 2) (sympForm (basisVec L 3) (basisVec L 2))⁻¹
    have hf1 := hfix01 (v - basisVec L 3) (by simp [hv0, basisVec]) (by simp [hv1, basisVec])
      (sympForm v (basisVec L 3))⁻¹
    have hf2 := hfix01 (basisVec L 3 - basisVec L 2) (by simp [basisVec]) (by simp [basisVec])
      (sympForm (basisVec L 3) (basisVec L 2))⁻¹
    refine ⟨t₂ * t₁, mul_mem (transvec_mem_gen _ _) (transvec_mem_gen _ _), ?_, ?_, ?_⟩
    · rw [Mat.coe_mul, Mat.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx0,
        hf1.1, hf2.1]
    · rw [Mat.coe_mul, Mat.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx1,
        hf1.2, hf2.2]
    · rw [Mat.coe_mul, Mat.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change t₂.val.mulVec (t₁.val.mulVec v) = basisVec L 2
      rw [transvec_send hv3_ne, transvec_send h32_ne]

private theorem exists_fix_all (x : Mat L)
    (hx0 : x.val.mulVec (basisVec L 0) = basisVec L 0)
    (hx1 : x.val.mulVec (basisVec L 1) = basisVec L 1)
    (hx2 : x.val.mulVec (basisVec L 2) = basisVec L 2) :
    ∃ t ∈ genMonoid (L := L), t * x = 1 := by
  let v : Fin 4 → L := x.val.mulVec (basisVec L 3)
  have hv0 : v 0 = 0 := by
    have h := sympForm_mulVec x (basisVec L 1) (basisVec L 3)
    rw [hx1, sympForm_basis_left, sympForm_basis_left] at h
    change -v 0 = -basisVec L 3 0 at h
    simp only [basisVec, Pi.single_apply, Fin.reduceEq, ite_false, neg_zero] at h
    exact neg_eq_zero.mp h
  have hv1 : v 1 = 0 := by
    have h := sympForm_mulVec x (basisVec L 0) (basisVec L 3)
    rw [hx0, sympForm_basis_left, sympForm_basis_left] at h
    change v 1 = basisVec L 3 1 at h
    simpa [basisVec] using h
  have hv3 : v 3 = 1 := by
    have h := sympForm_mulVec x (basisVec L 2) (basisVec L 3)
    rw [hx2, sympForm_basis_left, sympForm_basis_left] at h
    change v 3 = basisVec L 3 3 at h
    simpa [basisVec] using h
  have eq_one_of_cols (y : Mat L) (h0 : y.val.mulVec (basisVec L 0) = basisVec L 0)
      (h1 : y.val.mulVec (basisVec L 1) = basisVec L 1)
      (h2 : y.val.mulVec (basisVec L 2) = basisVec L 2)
      (h3 : y.val.mulVec (basisVec L 3) = basisVec L 3) : y = 1 := by
    apply Mat.ext
    intro i j
    have hj : y.val i j = (y.val.mulVec (basisVec L j)) i := by
      simp [basisVec, Matrix.mulVec_single]
    rw [hj, Mat.coe_one, Matrix.one_apply]
    fin_cases j
    · change (y.val.mulVec (basisVec L 0)) i = if i = 0 then 1 else 0
      rw [h0]; simp [basisVec, Pi.single_apply]
    · change (y.val.mulVec (basisVec L 1)) i = if i = 1 then 1 else 0
      rw [h1]; simp [basisVec, Pi.single_apply]
    · change (y.val.mulVec (basisVec L 2)) i = if i = 2 then 1 else 0
      rw [h2]; simp [basisVec, Pi.single_apply]
    · change (y.val.mulVec (basisVec L 3)) i = if i = 3 then 1 else 0
      rw [h3]; simp [basisVec, Pi.single_apply]
  by_cases hv2 : v 2 = 0
  · refine ⟨1, one_mem _, ?_⟩
    rw [one_mul]
    refine eq_one_of_cols x hx0 hx1 hx2 ?_
    ext i
    change v i = basisVec L 3 i
    fin_cases i <;> simp [hv0, hv1, hv2, hv3, basisVec]
  · have h3v : sympForm v (basisVec L 3) ≠ 0 := by simpa [sympForm_basis_right] using hv2
    let u := v - basisVec L 3
    let t := transvec u (sympForm v (basisVec L 3))⁻¹
    have hu0 : u 0 = 0 := by simp [u, hv0, basisVec]
    have hu1 : u 1 = 0 := by simp [u, hv1, basisVec]
    have hu3 : u 3 = 0 := by simp [u, hv3, basisVec]
    refine ⟨t, transvec_mem_gen _ _, eq_one_of_cols (t * x) ?_ ?_ ?_ ?_⟩
    · rw [Mat.coe_mul, ← Matrix.mulVec_mulVec, hx0]
      exact transvec_fix (by rw [sympForm_basis_left]; exact hu1)
    · rw [Mat.coe_mul, ← Matrix.mulVec_mulVec, hx1]
      exact transvec_fix (by rw [sympForm_basis_left]; simp [hu0])
    · rw [Mat.coe_mul, ← Matrix.mulVec_mulVec, hx2]
      exact transvec_fix (by rw [sympForm_basis_left]; exact hu3)
    · rw [Mat.coe_mul, ← Matrix.mulVec_mulVec]
      exact transvec_send h3v

theorem mem_genMonoid (x : Mat L) : x ∈ genMonoid (L := L) := by
  obtain ⟨t₁, ht₁, h1⟩ := exists_send_e0 x
  obtain ⟨t₂, ht₂, h20, h21⟩ := exists_fix_e0_e1 (t₁ * x) h1
  obtain ⟨t₃, ht₃, h30, h31, h32⟩ := exists_fix_e0_e1_e2 (t₂ * (t₁ * x)) h20 h21
  obtain ⟨t₄, ht₄, h4⟩ := exists_fix_all (t₃ * (t₂ * (t₁ * x))) h30 h31 h32
  have hprod : (t₄ * t₃ * t₂ * t₁) * x = 1 := by
    simpa only [mul_assoc] using h4
  have hx : x = (t₄ * t₃ * t₂ * t₁)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  rw [hx]
  exact inv_mem_gen (mul_mem (mul_mem (mul_mem ht₄ ht₃) ht₂) ht₁)

theorem transvec_induction {p : Mat L → Prop}
    (htransvec : ∀ (u : Fin 4 → L) (c : L), p (transvec u c))
    (hmul : ∀ x y, p x → p y → p (x * y)) (x : Mat L) : p x := by
  refine Submonoid.closure_induction ?_ ?_ ?_ (mem_genMonoid x)
  · rintro _ ⟨u, c, rfl⟩
    exact htransvec u c
  · rw [← transvec_zero (0 : Fin 4 → L)]
    exact htransvec 0 0
  · exact fun _ _ _ _ => hmul _ _

variable (K) [Algebra K L]

def atScalar (t : L) : L[X] →ₐ[K] L := (aeval t : L[X] →ₐ[L] L).restrictScalars K

theorem atScalar_apply (t : L) (p : L[X]) : atScalar K t p = eval t p :=
  congrFun (coe_aeval_eq_eval t) p

theorem path (x : Mat L) :
    ∃ p : Mat L[X], (matrices K).map (atScalar K (0 : L)) p = 1 ∧
      (matrices K).map (atScalar K (1 : L)) p = x := by
  induction x using transvec_induction with
  | htransvec u c =>
    refine ⟨transvec (fun i => C (u i)) (X * C c), ?_, ?_⟩
    · change Mat.map (atScalar K (0 : L)).toRingHom _ = (1 : Mat L)
      rw [map_transvec, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, atScalar_apply,
        eval_mul, eval_X, zero_mul, transvec_zero]
    · change Mat.map (atScalar K (1 : L)).toRingHom _ = transvec u c
      rw [map_transvec, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, atScalar_apply,
        eval_mul, eval_X, one_mul, eval_C]
      congr 1
      ext i
      exact (atScalar_apply K (1 : L) (C (u i))).trans eval_C
  | hmul x y hx hy =>
    obtain ⟨p, hp, hx⟩ := hx
    obtain ⟨q, hq, hy⟩ := hy
    refine ⟨p * q, ?_, ?_⟩
    · exact (map_mul ((matrices K).map (atScalar K (0 : L))) p q).trans
        ((congrArg₂ (· * ·) hp hq).trans (one_mul _))
    · exact (map_mul ((matrices K).map (atScalar K (1 : L))) p q).trans (congrArg₂ (· * ·) hx hy)

theorem path_regular {f : (matrices K).obj L → L} (hf : (matrices K).Regular f)
    (p : (matrices K).obj L[X]) :
    ∃ q : L[X], ∀ t : L, f ((matrices K).map (atScalar K t) p) = q.eval t := by
  obtain ⟨n, z, c, h⟩ := hf
  refine ⟨∑ i, C (c i) * (z i).app L[X] p, fun t => ?_⟩
  rw [h, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_mul, eval_C, (z i).natural, atScalar_apply]

theorem connected [Infinite L] :
    (matrices K).Connected (Set.univ : Set ((matrices K).obj L)) := by
  let F := matrices K
  have side (U V : Set (F.obj L)) (hU : F.Closed U) (hV : F.Closed V)
      (cover : Set.univ ⊆ U ∪ V) (ho : (1 : F.obj L) ∉ V) : Set.univ ⊆ U := by
    intro x _
    by_contra hn
    obtain ⟨f, hf, hfx, hfu⟩ := hU x hn
    obtain ⟨g, hg, hgo, hgv⟩ := hV 1 ho
    obtain ⟨p, hp, hx⟩ := path K (L := L) x
    obtain ⟨r, hr⟩ := path_regular K hf p
    obtain ⟨s, hs⟩ := path_regular K hg p
    have hz : r * s = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul, eval_zero, ← hr, ← hs]
      rcases cover (Set.mem_univ ((matrices K).map (atScalar K t) p)) with h | h
      · rw [hfu _ h, zero_mul]
      · rw [hgv _ h, mul_zero]
    rcases mul_eq_zero.mp hz with h | h
    · exact hfx (by rw [← hx, hr, h, eval_zero])
    · exact hgo (by rw [← hp, hs, h, eval_zero])
  refine ⟨⟨1, Set.mem_univ _⟩, fun U V hU hV cover disj => ?_⟩
  by_cases h : (1 : F.obj L) ∈ V
  · right
    apply side V U hV hU (by rw [Set.union_comm]; exact cover)
    intro h'
    have he : (1 : F.obj L) ∈ Set.univ ∩ U ∩ V := ⟨⟨Set.mem_univ _, h'⟩, h⟩
    exact Set.notMem_empty _ (disj ▸ he)
  · exact Or.inl (side U V hU hV cover h)

end
end CharTwo.Sp4
