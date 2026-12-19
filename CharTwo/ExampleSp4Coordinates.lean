import CharTwo.GroupFunctorReductive
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The symplectic group functor `Sp₄` and its coordinate algebra

We use the symplectic basis `e₁, f₁, e₂, f₂` indexed by `Fin 4` as `0, 1, 2, 3`,
with alternating form matrix `J = diag(J₂, J₂)` swapping `0 ↔ 1` and `2 ↔ 3`.
Over every commutative ring `R`, `Sp4.Mat R` consists of `4 × 4` matrices `g`
satisfying `gᵀ * J * g = J`, with explicit inverse `g⁻¹ = -J * gᵀ * J` (which
simplifies to `J * gᵀ * J` in characteristic two). The quotient of the
16-variable polynomial ring by the symplectic equations represents this functor,
yielding the affine group scheme `Sp4.group K`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

/-- Involution on `Fin 4` swapping `e₁ ↔ f₁` (`0 ↔ 1`) and `e₂ ↔ f₂` (`2 ↔ 3`). -/
def swap : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

@[simp] theorem swap_swap (i : Fin 4) : swap (swap i) = i := by
  fin_cases i <;> rfl

/-- The standard alternating symplectic form matrix in the interleaved basis `(e₁, f₁, e₂, f₂)`. -/
def J (R : Type) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -1
    | 2, 3 => 1
    | 3, 2 => -1
    | _, _ => 0

theorem J_transpose : (J R).transpose = -J R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

theorem J_mul_J : J R * J R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_four]

theorem map_J (f : R →+* S) : f.mapMatrix (J R) = J S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

theorem J_charTwo [CharP R 2] (i j : Fin 4) :
    J R i j = if j = swap i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [J, swap, CharTwo.neg_eq]

theorem J_transpose_charTwo [CharP R 2] : (J R).transpose = J R := by
  ext i j
  rw [Matrix.transpose_apply, J_charTwo, J_charTwo]
  fin_cases i <;> fin_cases j <;> rfl

theorem J_mul_J_charTwo [CharP R 2] : J R * J R = (1 : Matrix (Fin 4) (Fin 4) R) := by
  rw [J_mul_J]
  ext i j
  simp [CharTwo.neg_eq]

/-- The symplectic pairing `⟨u, v⟩ = uᵀ J v = u₀ v₁ - u₁ v₀ + u₂ v₃ - u₃ v₂`. -/
def sympForm (u v : Fin 4 → R) : R :=
  u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2

theorem J_mulVec_apply (v : Fin 4 → R) (i : Fin 4) :
    (J R).mulVec v i =
      match i with
      | 0 => v 1
      | 1 => -v 0
      | 2 => v 3
      | 3 => -v 2 := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, J]

theorem sympForm_eq_dot (u v : Fin 4 → R) :
    sympForm u v = dotProduct u ((J R).mulVec v) := by
  simp only [sympForm, dotProduct, Fin.sum_univ_four, J_mulVec_apply]
  ring

theorem sympForm_self (u : Fin 4 → R) : sympForm u u = 0 := by
  unfold sympForm; ring

theorem sympForm_skew (u v : Fin 4 → R) : sympForm u v = -sympForm v u := by
  unfold sympForm; ring

/-- The symplectic group `Sp₄(R)` of `4 × 4` matrices preserving `J`. -/
abbrev Mat (R : Type) [CommRing R] :=
  {g : Matrix (Fin 4) (Fin 4) R // g.transpose * J R * g = J R}

namespace Mat

theorem ext {x y : Mat R} (h : ∀ i j, x.val i j = y.val i j) : x = y :=
  Subtype.ext (Matrix.ext h)

theorem mul_apply_val (x y : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (x * y) i j = x i 0 * y 0 j + x i 1 * y 1 j + x i 2 * y 2 j + x i 3 * y 3 j :=
  Matrix.mul_apply.trans (Fin.sum_univ_four _)

theorem inv_mul_eq_one (g : Mat R) :
    (-J R * g.val.transpose * J R) * g.val = (1 : Matrix (Fin 4) (Fin 4) R) := by
  calc
    (-J R * g.val.transpose * J R) * g.val
        = -J R * (g.val.transpose * J R * g.val) := by simp [Matrix.mul_assoc]
    _ = -J R * J R := by rw [g.prop]
    _ = -(J R * J R) := by rw [Matrix.neg_mul]
    _ = 1 := by rw [J_mul_J, neg_neg]

theorem mapMatrix_transpose (f : R →+* S) (M : Matrix (Fin 4) (Fin 4) R) :
    f.mapMatrix M.transpose = (f.mapMatrix M).transpose := by
  ext i j; rfl

theorem mul_inv_eq_one (g : Mat R) :
    g.val * (-J R * g.val.transpose * J R) = (1 : Matrix (Fin 4) (Fin 4) R) := by
  have hL := inv_mul_eq_one g
  have hdet : IsUnit g.val.det := Matrix.isUnit_det_of_left_inverse hL
  have hinv : g.val⁻¹ = -J R * g.val.transpose * J R := Matrix.inv_eq_left_inv hL
  rw [← hinv]
  exact Matrix.mul_nonsing_inv g.val hdet

theorem mul_J_mul_transpose (g : Mat R) :
    g.val * J R * g.val.transpose = J R := by
  have h := congrArg (fun M => M * J R) (mul_inv_eq_one g)
  rw [Matrix.one_mul] at h
  calc
    g.val * J R * g.val.transpose
        = g.val * (-J R * g.val.transpose * (-(1 : Matrix (Fin 4) (Fin 4) R))) := by
            simp [Matrix.mul_assoc]
    _ = g.val * (-J R * g.val.transpose * (J R * J R)) := by rw [J_mul_J]
    _ = (g.val * (-J R * g.val.transpose * J R)) * J R := by simp [Matrix.mul_assoc]
    _ = J R := h

theorem inv_mem (g : Mat R) :
    (-J R * g.val.transpose * J R).transpose * J R * (-J R * g.val.transpose * J R) = J R := by
  have ht : (-J R * g.val.transpose * J R).transpose = -J R * g.val * J R := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
      J_transpose]
    simp [Matrix.mul_assoc]
  rw [ht]
  calc
    (-J R * g.val * J R) * J R * (-J R * g.val.transpose * J R)
        = -J R * g.val * (J R * J R) * (-J R * g.val.transpose * J R) := by simp [Matrix.mul_assoc]
    _ = -J R * g.val * (-(1 : Matrix (Fin 4) (Fin 4) R)) * (-J R * g.val.transpose * J R) := by
          rw [J_mul_J]
    _ = -J R * (g.val * J R * g.val.transpose) * J R := by simp [Matrix.mul_assoc]
    _ = -J R * J R * J R := by rw [mul_J_mul_transpose]
    _ = -(J R * J R) * J R := by rw [Matrix.neg_mul]
    _ = J R := by rw [J_mul_J, neg_neg, Matrix.one_mul]

instance : Group (Mat R) where
  one := ⟨1, by simp⟩
  mul x y := ⟨x.val * y.val, by
    calc
      (x.val * y.val).transpose * J R * (x.val * y.val)
          = y.val.transpose * (x.val.transpose * J R * x.val) * y.val := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = y.val.transpose * J R * y.val := by rw [x.prop]
      _ = J R := y.prop⟩
  inv g := ⟨-J R * g.val.transpose * J R, inv_mem g⟩
  mul_assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (Matrix.one_mul _)
  mul_one _ := Subtype.ext (Matrix.mul_one _)
  inv_mul_cancel g := Subtype.ext (inv_mul_eq_one g)

@[simp] theorem coe_one : ((1 : Mat R).val) = 1 := rfl
@[simp] theorem coe_mul (x y : Mat R) : (x * y).val = x.val * y.val := rfl
@[simp] theorem coe_inv (x : Mat R) : (x⁻¹).val = -J R * x.val.transpose * J R := rfl

theorem coe_inv_charTwo [CharP R 2] (x : Mat R) :
    (x⁻¹).val = J R * x.val.transpose * J R := by
  rw [coe_inv]
  ext i j
  simp [CharTwo.neg_eq]

theorem mul_apply (x y : Mat R) (i j : Fin 4) :
    (x * y).val i j =
      x.val i 0 * y.val 0 j + x.val i 1 * y.val 1 j +
      x.val i 2 * y.val 2 j + x.val i 3 * y.val 3 j :=
  mul_apply_val x.val y.val i j

def map (f : R →+* S) : Mat R →* Mat S where
  toFun x := ⟨f.mapMatrix x.val, by
    have h := congrArg f.mapMatrix x.prop
    rw [map_mul, map_mul, map_J, mapMatrix_transpose] at h
    exact h⟩
  map_one' := Subtype.ext (by ext i j; by_cases h : i = j <;> simp [h])
  map_mul' _ _ := Subtype.ext (map_mul f.mapMatrix _ _)

@[simp] theorem map_apply (f : R →+* S) (x : Mat R) (i j : Fin 4) :
    (map f x).val i j = f (x.val i j) := rfl

end Mat

/-- Symplectic transvection `v ↦ v + c ⟨v, u⟩ u` along `u : Fin 4 → R`. -/
def transvec (u : Fin 4 → R) (c : R) : Mat R :=
  ⟨1 + c • Matrix.of (fun a b => u a * ((J R).mulVec u) b), by
    let w : Fin 4 → R := (J R).mulVec u
    let E : Matrix (Fin 4) (Fin 4) R := Matrix.of (fun a b => u a * w b)
    have hEJ : E.transpose * J R + J R * E = 0 := by
      ext a b
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply,
        E, w, Matrix.of_apply, Fin.sum_univ_four, J_mulVec_apply]
      fin_cases a <;> fin_cases b <;> simp [J] <;> ring
    have hEJE : E.transpose * J R * E = 0 := by
      ext a b
      simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply,
        E, w, Matrix.of_apply, Fin.sum_univ_four, J_mulVec_apply]
      fin_cases a <;> fin_cases b <;> simp [J] <;> ring
    change (1 + c • E).transpose * J R * (1 + c • E) = J R
    calc
      (1 + c • E).transpose * J R * (1 + c • E)
          = (J R + c • (E.transpose * J R)) * (1 + c • E) := by
              rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
                Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = J R + c • (E.transpose * J R + J R * E) + (c * c) • (E.transpose * J R * E) := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, smul_smul, smul_add]
            abel
      _ = J R := by rw [hEJ, hEJE, smul_zero, smul_zero, add_zero, add_zero]⟩

theorem transvec_apply (u : Fin 4 → R) (c : R) (a b : Fin 4) :
    (transvec u c).val a b =
      (if a = b then 1 else 0) + c * (u a * ((J R).mulVec u) b) := by
  simp [transvec, Matrix.one_apply]

theorem transvec_mulVec (u v : Fin 4 → R) (c : R) :
    (transvec u c).val.mulVec v = v + (c * sympForm v u) • u := by
  ext a
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [transvec_apply, J_mulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sympForm]
  fin_cases a <;> simp <;> ring

theorem map_transvec (f : R →+* S) (u : Fin 4 → R) (c : R) :
    Mat.map f (transvec u c) = transvec (f ∘ u) (f c) := by
  apply Mat.ext
  intro a b
  rw [Mat.map_apply, transvec_apply, transvec_apply, map_add, map_mul, map_mul]
  have h1 : f (if a = b then 1 else 0) = if a = b then 1 else 0 := by split_ifs <;> simp
  rw [h1]
  congr 2
  fin_cases b <;> simp [J_mulVec_apply]

theorem noncommuting [Nontrivial R] :
    transvec (![1, 0, 0, 0] : Fin 4 → R) 1 * transvec (![0, 1, 0, 0] : Fin 4 → R) 1 ≠
    transvec (![0, 1, 0, 0] : Fin 4 → R) 1 * transvec (![1, 0, 0, 0] : Fin 4 → R) 1 := by
  intro h
  have e := congrArg (fun x : Mat R => x.val 0 0) h
  simp only [Mat.mul_apply, transvec_apply, J_mulVec_apply] at e
  simp at e

/-! ## The group functor and representing coordinate ring -/

variable (K)

def matrices : GroupFunctor K where
  obj R _ _ := Mat R
  group _ _ _ := inferInstance
  map u := Mat.map u.toRingHom
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

abbrev Index := Fin 4 × Fin 4
abbrev Poly := MvPolynomial Index K

def genericPolyMatrix : Matrix (Fin 4) (Fin 4) (Poly K) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

def relMatrix : Matrix (Fin 4) (Fin 4) (Poly K) :=
  (genericPolyMatrix K).transpose * J (Poly K) * genericPolyMatrix K - J (Poly K)

def ideal : Ideal (Poly K) :=
  Ideal.span (Set.range fun p : Index => relMatrix K p.1 p.2)

abbrev Coord := Poly K ⧸ ideal K
abbrev quotient : Poly K →ₐ[K] Coord K := Ideal.Quotient.mkₐ K (ideal K)

def entry (i j : Fin 4) : Coord K := quotient K (MvPolynomial.X (i, j))

theorem symp_relation :
    (Matrix.of (entry K)).transpose * J (Coord K) * Matrix.of (entry K) = J (Coord K) := by
  ext i j
  have h : quotient K (relMatrix K i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i, j), rfl⟩)
  have hm : (quotient K).toRingHom.mapMatrix (genericPolyMatrix K) = Matrix.of (entry K) := by
    ext a b; rfl
  have hrel : (quotient K).toRingHom.mapMatrix (relMatrix K) =
      (Matrix.of (entry K)).transpose * J (Coord K) * Matrix.of (entry K) - J (Coord K) := by
    rw [relMatrix, map_sub, map_mul, map_mul, Mat.mapMatrix_transpose, hm, map_J]
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) (Coord K) => M i j) hrel
  change quotient K (relMatrix K i j) = _ at hij
  rw [h, Matrix.sub_apply] at hij
  exact sub_eq_zero.mp hij.symm

def generic : Mat (Coord K) := ⟨Matrix.of (entry K), symp_relation K⟩

theorem generic_entry (i j : Fin 4) : (generic K).val i j = entry K i j := rfl

theorem finite_type : Algebra.FiniteType K (Coord K) :=
  Algebra.FiniteType.of_surjective (quotient K) (Ideal.Quotient.mkₐ_surjective _ _)

variable [Algebra K R] [Algebra K S]

def evaluate (x : Mat R) : Coord K →ₐ[K] R := by
  let f := MvPolynomial.aeval (R := K) (fun i : Index => x.val i.1 i.2)
  have h : ideal K ≤ RingHom.ker f.toRingHom := by
    rw [ideal, Ideal.span_le]
    rintro _ ⟨p, rfl⟩
    change f (relMatrix K p.1 p.2) = 0
    have hm : f.toRingHom.mapMatrix (genericPolyMatrix K) = x.val := by
      ext a b; exact MvPolynomial.aeval_X (R := K) (fun t : Index => x.val t.1 t.2) (a, b)
    have hrel : f.toRingHom.mapMatrix (relMatrix K) = 0 := by
      rw [relMatrix, map_sub, map_mul, map_mul, Mat.mapMatrix_transpose, hm, map_J, x.prop, sub_self]
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M p.1 p.2) hrel
  exact Ideal.Quotient.liftₐ (ideal K) f (fun _ ha => h ha)

theorem eval_entry (x : Mat R) (i j : Fin 4) :
    evaluate K x (entry K i j) = x.val i j :=
  MvPolynomial.aeval_X (R := K) (fun t : Index => x.val t.1 t.2) (i, j)

theorem hom_ext {p q : Coord K →ₐ[K] R}
    (h : ∀ i j, p (entry K i j) = q (entry K i j)) : p = q :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext (fun t => h t.1 t.2))

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K →ₐ[K] R) ≃ Mat R where
  toFun p := Mat.map p.toRingHom (generic K)
  invFun := evaluate K
  left_inv _ := hom_ext K fun i j => eval_entry K _ i j
  right_inv x := Mat.ext (eval_entry K x)

theorem chart_entry (p : Coord K →ₐ[K] R) (i j : Fin 4) :
    (chart K R p).val i j = p (entry K i j) := rfl

def coordinates : (matrices K).Coordinates (Coord K) where
  chart := chart K
  natural _ _ := rfl

abbrev group := (coordinates K).groupScheme

def points (R : Type) [CommRing R] [Algebra K R] : (group K).Point R ≃* Mat R :=
  (coordinates K).points R

theorem points_entry (x : (group K).Point R) (i j : Fin 4) :
    (points K R x).val i j = x.eval (entry K i j) := rfl

theorem points_symm_eval (x : Mat R) (i j : Fin 4) :
    ((points K R).symm x).eval (entry K i j) = x.val i j :=
  eval_entry K x i j

theorem counit (i j : Fin 4) : (group K).ε (entry K i j) = (1 : Mat K).val i j :=
  eval_entry K _ _ _

theorem inverse (i j : Fin 4) : (group K).σ (entry K i j) = (generic K)⁻¹.val i j :=
  eval_entry K _ _ _

theorem coord_char [CharP K 2] : CharP (Coord K) 2 := by
  let := (group K).nontrivial_ring
  exact CharP.of_ringHom_of_ne_zero (algebraMap K (Coord K)) 2 (by decide)

end
end CharTwo.Sp4
