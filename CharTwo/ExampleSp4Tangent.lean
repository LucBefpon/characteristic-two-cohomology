import CharTwo.ExampleSp4Reductive
import CharTwo.VertexMatrixConeJets
import CharTwo.TangentPoints

/-!
# Tangent coordinates of `Sp₄`

Over any commutative `K`-algebra `R` (with `char K = 2`), the tangent matrices
`M` to `Sp₄` at the identity satisfy `Mᵀ J + J M = 0`, equivalently `(M J)ᵀ = M J`
(`Z = M J` symmetric). Dual-number points `1 + ε M` realize every such matrix,
so the ten upper-triangular symmetric entries `Z_{ij}` (`i ≤ j`) are independent
linear coordinates on `Lie(Sp₄)`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup AffineGroup.DualTest MvPolynomial Symbol.Jets

variable (K : Type) [Field K] [CharP K 2]
variable {R : Type} [CommRing R] [Algebra K R]

theorem two_eq_zero_alg (K : Type) [Field K] [CharP K 2] {R : Type} [CommRing R] [Algebra K R] :
    (2 : R) = 0 := by
  rw [← map_ofNat (algebraMap K R) 2, CharTwo.two_eq_zero, map_zero]

theorem add_self_alg (K : Type) [Field K] [CharP K 2] {R : Type} [CommRing R] [Algebra K R] (x : R) :
    x + x = 0 := by
  have h : (2 : R) * x = 0 := by rw [two_eq_zero_alg K, zero_mul]
  rwa [two_mul] at h

theorem neg_eq_self_alg (K : Type) [Field K] [CharP K 2] {R : Type} [CommRing R] [Algebra K R] (x : R) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (add_self_alg K x)

theorem sub_eq_add_alg (K : Type) [Field K] [CharP K 2] {R : Type} [CommRing R] [Algebra K R] (x y : R) :
    x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_alg K]

theorem J_apply_alg (K : Type) [Field K] [CharP K 2] {R : Type} [CommRing R] [Algebra K R] (i j : Fin 4) :
    J R i j = if j = swap i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [J, swap, neg_eq_self_alg K]

theorem mul_J_apply_alg (K : Type) [Field K] [CharP K 2] {R : Type} [CommRing R] [Algebra K R]
    (M : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (M * J R) i j = M i (swap j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swap j)]
  · rw [J_apply_alg K, swap_swap, ite_eq_left rfl, mul_one]
  · intro k _ hkj
    rw [J_apply_alg K]
    have hne : j ≠ swap k := fun h => hkj (by rw [h, swap_swap])
    rw [ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ (swap j)) h

theorem sympLie_iff_mul_J_symm {S : Type} [CommRing S] (M : Matrix (Fin 4) (Fin 4) S) :
    M.transpose * J S + J S * M = 0 ↔ (M * J S).transpose = M * J S := by
  constructor
  · intro h
    have h1 : M.transpose * J S = -(J S * M) := eq_neg_of_add_eq_zero_left h
    have h2 : M.transpose = J S * M * J S := by
      have h3 := congrArg (fun X => X * J S) h1
      rw [Matrix.mul_assoc, J_mul_J, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul] at h3
      exact neg_inj.mp h3
    rw [Matrix.transpose_mul, J_transpose, h2, Matrix.neg_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, J_mul_J, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, neg_neg]
  · intro h
    have h1 : -J S * M.transpose = M * J S := by
      rw [← J_transpose, ← Matrix.transpose_mul, h]
    have h2 : M.transpose = J S * M * J S := by
      have h3 := congrArg (fun X => J S * X) h1
      rw [← Matrix.mul_assoc, Matrix.mul_neg, J_mul_J, neg_neg, Matrix.one_mul] at h3
      exact h3.trans (Matrix.mul_assoc _ _ _).symm
    have h3 : M.transpose * J S = -(J S * M) := by
      rw [h2, Matrix.mul_assoc, J_mul_J, Matrix.mul_neg, Matrix.mul_one]
    rw [h3, neg_add_cancel]

/-- Linear coordinates `z_{ij}` (entries of `z ∈ sp₄`) in `(group K).Q`. -/
abbrev zJet (i j : Fin 4) : (group K).Q := (group K).linearJet (entry K i j)

/-- Symmetric coordinates `Z_{ij} = (z J)_{ij} = z_{i, swap j}` in `(group K).Q`. -/
abbrev Z (i j : Fin 4) : (group K).Q := zJet K i (swap j)

theorem zJet_eq_Z (i j : Fin 4) : zJet K i j = Z K i (swap j) := by
  rw [Z, swap_swap]

theorem Z_symm (i j : Fin 4) : Z K i j = Z K j i := by
  have hrel := congrArg (fun M : Matrix (Fin 4) (Fin 4) (Coord K) =>
    (group K).linearJet (M (swap i) (swap j))) (symp_relation K)
  have hrhs : (group K).linearJet (J (Coord K) (swap i) (swap j)) = 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [J, swap, linearJet_one]
  rw [hrhs] at hrel
  have hlhs :
      ((Matrix.of (entry K)).transpose * J (Coord K) * Matrix.of (entry K)) (swap i) (swap j) =
        ∑ b : Fin 4, entry K (swap b) (swap i) * entry K b (swap j) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (swap b)]
    · rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, J_apply_alg K, swap_swap,
        ite_eq_left rfl, mul_one]
    · intro a _ hab
      rw [J_apply_alg K]
      have hne : b ≠ swap a := fun h => hab (by rw [h, swap_swap])
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ (swap b)) h
  have hsum :
      (group K).linearJet (∑ b : Fin 4, entry K (swap b) (swap i) * entry K b (swap j)) =
        Z K j i + Z K i j := by
    rw [map_sum]
    have hterm (b : Fin 4) :
        (group K).linearJet (entry K (swap b) (swap i) * entry K b (swap j)) =
          (if swap b = swap i then Z K b j else 0) +
          (if b = swap j then Z K (swap b) i else 0) := by
      rw [linearJet_product, counit, counit, Mat.coe_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp [Z]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : ∑ b : Fin 4, (if swap b = swap i then Z K b j else 0) = Z K i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        have hne : swap b ≠ swap i := fun h => hb (by rw [← swap_swap b, h, swap_swap])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ∑ b : Fin 4, (if b = swap j then Z K (swap b) i else 0) = Z K j i := by
      rw [Finset.sum_eq_single (swap j)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ (swap j)) h
    rw [h1, h2, add_comm]
  rw [hlhs, hsum] at hrel
  have hsub : Z K j i = -Z K i j := eq_neg_of_add_eq_zero_left hrel
  have hneg : -Z K i j = Z K i j := neg_eq_self_alg K (Z K i j)
  rw [hneg] at hsub
  exact hsub.symm

theorem jet_ext {p q : (group K).Q →ₐ[K] R}
    (h : ∀ i j : Fin 4, i ≤ j → p (Z K i j) = q (Z K i j)) : p = q := by
  have hallZ (i j : Fin 4) : p (Z K i j) = q (Z K i j) := by
    rcases le_total i j with hij | hji
    · exact h i j hij
    · rw [Z_symm K i j]; exact h j i hji
  have hall (i j : Fin 4) : p (zJet K i j) = q (zJet K i j) := by
    rw [zJet_eq_Z]; exact hallZ i (swap j)
  apply (group K).vector_injective
  apply LinearMap.ext
  intro z
  rw [vector_apply, vector_apply]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) z
  induction f using MvPolynomial.induction_on with
  | C r => rw [C_eq_algebraMap, AlgHom.commutes, linearJet_scalar, map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f t hf =>
    have ht : p ((group K).linearJet (quotient K (X t))) =
        q ((group K).linearJet (quotient K (X t))) := hall t.1 t.2
    change p ((group K).linearJet (quotient K _)) = q ((group K).linearJet (quotient K _))
    rw [map_mul, linearJet_product, map_add, map_add, map_smul, map_smul, map_smul, map_smul, ht]
    exact congrArg (fun y => _ + _ • y) hf

omit [Field K] [CharP K 2] [Algebra K R] in
theorem tangent_symp (M : Matrix (Fin 4) (Fin 4) R) (hM : M.transpose * J R + J R * M = 0) :
    (identityPlus M).transpose * J (Trunc R 2) * identityPlus M = J (Trunc R 2) := by
  let f := algebraMap R (Trunc R 2)
  let e := epsilon R
  have he : e * e = 0 := epsilon_square R
  let A : Matrix (Fin 4) (Fin 4) (Trunc R 2) := M.map f
  have hMf : A.transpose * J (Trunc R 2) + J (Trunc R 2) * A = 0 := by
    have h := congrArg f.mapMatrix hM
    rw [map_add, map_mul, map_mul, map_zero, Mat.mapMatrix_transpose, map_J] at h
    exact h
  have hsmulL (c : Trunc R 2) (X Y : Matrix (Fin 4) (Fin 4) (Trunc R 2)) :
      (c • X) * Y = c • (X * Y) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hsmulR (c : Trunc R 2) (X Y : Matrix (Fin 4) (Fin 4) (Trunc R 2)) :
      X * (c • Y) = c • (X * Y) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hid : identityPlus M = 1 + e • A := rfl
  rw [hid]
  calc
    (1 + e • A).transpose * J (Trunc R 2) * (1 + e • A)
        = (J (Trunc R 2) + e • (A.transpose * J (Trunc R 2))) * (1 + e • A) := by
            rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
              Matrix.add_mul, Matrix.one_mul, hsmulL]
    _ = J (Trunc R 2) + e • (A.transpose * J (Trunc R 2) + J (Trunc R 2) * A) +
          (e * e) • (A.transpose * J (Trunc R 2) * A) := by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hsmulR, hsmulL, hsmulR,
            smul_smul, smul_add]
          abel
    _ = J (Trunc R 2) := by
          rw [hMf, he, smul_zero, add_zero]
          ext i j; simp

omit [Field K] [CharP K 2] [Algebra K R] in
def dual (M : Matrix (Fin 4) (Fin 4) R) (hM : M.transpose * J R + J R * M = 0) :
    Mat (Trunc R 2) :=
  ⟨identityPlus M, tangent_symp M hM⟩

def dualPoint (M : Matrix (Fin 4) (Fin 4) R) (hM : M.transpose * J R + J R * M = 0) :
    (group K).Point (Trunc R 2) :=
  ⟨evaluate K (dual M hM)⟩

omit [CharP K 2] in
theorem dual_origin (M : Matrix (Fin 4) (Fin 4) R) (hM : M.transpose * J R + J R * M = 0) :
    Point.extend (origin K R) (dualPoint K M hM) = 1 := by
  apply Point.ext
  apply hom_ext
  intro i j
  change origin K R (evaluate K (dual M hM) (entry K i j)) = _
  rw [eval_entry, Point.one_eval, counit]
  have he := congrArg (fun N : Matrix (Fin 4) (Fin 4) R => N i j)
    (origin_identityPlus (K := K) M)
  refine he.trans ?_
  change (1 : Matrix (Fin 4) (Fin 4) R) i j = algebraMap K R ((1 : Matrix _ _ K) i j)
  simp only [Matrix.one_apply, apply_ite (algebraMap K R), map_zero, map_one]

def atMatrix (M : Matrix (Fin 4) (Fin 4) R) (hM : M.transpose * J R + J R * M = 0) :
    (group K).Q →ₐ[K] R :=
  (group K).ofVector ((DualTest.slope K R).comp (dualPoint K M hM).eval.toLinearMap)

theorem atMatrix_zJet (M : Matrix (Fin 4) (Fin 4) R) (hM : M.transpose * J R + J R * M = 0)
    (i j : Fin 4) : atMatrix K M hM (zJet K i j) = M i j := by
  have hder := slope_derives (dualPoint K M hM)
  rw [dual_origin] at hder
  rw [← vector_apply, atMatrix, vector_ofVector _ hder]
  change DualTest.slope K R (evaluate K (dual M hM) (entry K i j)) = _
  rw [eval_entry]
  exact congrArg (fun N : Matrix (Fin 4) (Fin 4) R => N i j)
    (slope_identityPlus (K := K) M)

theorem atMatrix_Z (M : Matrix (Fin 4) (Fin 4) R) (hM : M.transpose * J R + J R * M = 0)
    (i j : Fin 4) : atMatrix K M hM (Z K i j) = (M * J R) i j := by
  rw [Z, atMatrix_zJet]
  exact (mul_J_apply_alg K M i j).symm

end
end CharTwo.Sp4
