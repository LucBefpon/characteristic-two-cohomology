import CharTwo.ExampleSp4Connected
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trivial unipotent radical of `Sp₄` in characteristic two

Over any characteristic-two field `L`, every element `x` of a normal 2-power
torsion subgroup `U ⊴ Sp₄(L)` has trace `0`. Conjugating by symplectic
transvections `T(u, 1)` gives `0 = tr(x * T(u, 1) * x * T(u, 1)⁻¹) = (uᵀ J x u)²`,
so `uᵀ J x u = 0` for all `u ∈ L⁴`. This forces `J x` symmetric and `x² = 1`.
Applying the same quadratic vanishing to `y = x * T(u, 1) * x * T(u, 1) ∈ U`
gives `⟨(x + 1) u, v⟩² = 0` for all `u, v ∈ L⁴`, forcing `x = 1`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

variable {R L : Type} [CommRing R] [Field L]

def tr (x : Mat R) : R := x.val.trace

theorem tr_eq (x : Mat R) :
    tr x = x.val 0 0 + x.val 1 1 + x.val 2 2 + x.val 3 3 :=
  Fin.sum_univ_four _

theorem tr_one [CharP R 2] : tr (1 : Mat R) = 0 := by
  rw [tr_eq]
  change (1 : R) + 1 + 1 + 1 = 0
  rw [CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]

theorem tr_square [CharP R 2] (x : Mat R) : tr (x ^ 2) = tr x ^ 2 := by
  rw [pow_two, tr_eq, tr_eq, Mat.mul_apply, Mat.mul_apply, Mat.mul_apply, Mat.mul_apply]
  have h :
      (x.val 0 0 * x.val 0 0 + x.val 0 1 * x.val 1 0 + x.val 0 2 * x.val 2 0 + x.val 0 3 * x.val 3 0) +
      (x.val 1 0 * x.val 0 1 + x.val 1 1 * x.val 1 1 + x.val 1 2 * x.val 2 1 + x.val 1 3 * x.val 3 1) +
      (x.val 2 0 * x.val 0 2 + x.val 2 1 * x.val 1 2 + x.val 2 2 * x.val 2 2 + x.val 2 3 * x.val 3 2) +
      (x.val 3 0 * x.val 0 3 + x.val 3 1 * x.val 1 3 + x.val 3 2 * x.val 2 3 + x.val 3 3 * x.val 3 3) =
      (x.val 0 0 + x.val 1 1 + x.val 2 2 + x.val 3 3) ^ 2 +
      ((x.val 0 1 * x.val 1 0 + x.val 0 2 * x.val 2 0 + x.val 0 3 * x.val 3 0 +
        x.val 1 2 * x.val 2 1 + x.val 1 3 * x.val 3 1 + x.val 2 3 * x.val 3 2 -
        (x.val 0 0 * x.val 1 1 + x.val 0 0 * x.val 2 2 + x.val 0 0 * x.val 3 3 +
         x.val 1 1 * x.val 2 2 + x.val 1 1 * x.val 3 3 + x.val 2 2 * x.val 3 3)) +
       (x.val 0 1 * x.val 1 0 + x.val 0 2 * x.val 2 0 + x.val 0 3 * x.val 3 0 +
        x.val 1 2 * x.val 2 1 + x.val 1 3 * x.val 3 1 + x.val 2 3 * x.val 3 2 -
        (x.val 0 0 * x.val 1 1 + x.val 0 0 * x.val 2 2 + x.val 0 0 * x.val 3 3 +
         x.val 1 1 * x.val 2 2 + x.val 1 1 * x.val 3 3 + x.val 2 2 * x.val 3 3))) := by ring
  rw [h, CharTwo.add_self_eq_zero, add_zero]

theorem transvec_inv_charTwo [CharP R 2] (u : Fin 4 → R) (c : R) :
    (transvec u c)⁻¹ = transvec u c := by
  rw [transvec_inv, CharTwo.neg_eq]

private theorem dotProduct_J_mulVec_left [CharP R 2] (u v : Fin 4 → R) :
    dotProduct ((J R).mulVec u) v = sympForm u v := by
  calc
    dotProduct ((J R).mulVec u) v
        = dotProduct (Matrix.vecMul u (J R).transpose) v := by rw [Matrix.vecMul_transpose]
    _ = dotProduct u ((J R).transpose.mulVec v) := (Matrix.dotProduct_mulVec u (J R).transpose v).symm
    _ = sympForm u v := by rw [J_transpose_charTwo, sympForm_eq_dot]

theorem tr_conj_transvec [CharP R 2] (u : Fin 4 → R) (x : Mat R) :
    tr (x * (transvec u 1 * x * (transvec u 1)⁻¹)) =
      tr (x ^ 2) + (sympForm u (x.val.mulVec u)) ^ 2 := by
  rw [transvec_inv_charTwo, tr, tr, pow_two]
  let w : Fin 4 → R := (J R).mulVec u
  let E : Matrix (Fin 4) (Fin 4) R := Matrix.of fun a b => u a * w b
  have hT : (transvec u (1 : R)).val = 1 + E := by
    ext a b; simp [transvec_apply, Matrix.one_apply, E, w]
  have hexp :
      (x * (transvec u 1 * x * transvec u 1)).val =
        (x.val * x.val) + (x.val * E * x.val + x.val * x.val * E) +
          (x.val * E * x.val * E) := by
    simp only [Mat.coe_mul, hT, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  have hmid : (x.val * E * x.val).trace + (x.val * x.val * E).trace = 0 := by
    have hcomm : (x.val * E * x.val).trace = (x.val * x.val * E).trace := by
      rw [Matrix.trace_mul_comm (x.val * E) x.val, Matrix.mul_assoc]
    rw [hcomm, CharTwo.add_self_eq_zero]
  rw [hmid, add_zero]
  congr 1
  have hxE (a b : Fin 4) : (x.val * E) a b = (x.val.mulVec u a) * w b := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [E, Matrix.of_apply]; ring
  rw [Matrix.mul_assoc (x.val * E) x.val E]
  have htr : ((x.val * E) * (x.val * E)).trace = (dotProduct w (x.val.mulVec u)) ^ 2 := by
    rw [Matrix.trace, pow_two]
    change ∑ a : Fin 4, ∑ b : Fin 4, (x.val * E) a b * (x.val * E) b a =
      (∑ a : Fin 4, w a * (x.val.mulVec u a)) * (∑ b : Fin 4, w b * (x.val.mulVec u b))
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hxE, hxE]; ring
  rw [htr, dotProduct_J_mulVec_left]

variable [CharP L 2]

theorem unipotent_trace {x : Mat L} (n : ℕ) (h : x ^ (2 ^ n : ℕ) = 1) : tr x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_one] at h
    rw [h, tr_one]
  | succ n ih =>
    rw [pow_succ', pow_mul] at h
    have hsq : tr x ^ 2 = 0 := tr_square x ▸ ih h
    exact eq_zero_of_pow_eq_zero hsq

theorem trivial_radical (U : Subgroup (Mat L)) (hn : U.Normal)
    (hu : ∀ u ∈ U, ∃ n : ℕ, u ^ (2 ^ n : ℕ) = 1) : U = ⊥ := by
  have htr_zero (y : Mat L) (hy : y ∈ U) : tr y = 0 := by
    obtain ⟨n, h⟩ := hu y hy
    exact unipotent_trace n h
  have hquad (y : Mat L) (hy : y ∈ U) (u : Fin 4 → L) : sympForm u (y.val.mulVec u) = 0 := by
    have hm := htr_zero _ (U.mul_mem hy (hn.conj_mem y hy (transvec u 1)))
    rw [tr_conj_transvec u y, htr_zero _ (U.pow_mem hy 2), zero_add] at hm
    exact eq_zero_of_pow_eq_zero hm
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hsym : (J L * x.val).transpose = J L * x.val := by
    have hbil (u v : Fin 4 → L) :
        dotProduct u ((J L * x.val).mulVec v) = dotProduct v ((J L * x.val).mulVec u) := by
      have h0 := hquad x hx (u + v)
      have hu0 := hquad x hx u
      have hv0 := hquad x hx v
      simp only [sympForm_eq_dot, Matrix.mulVec_mulVec] at h0 hu0 hv0
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hu0, hv0,
        zero_add, add_zero] at h0
      exact (CharTwo.add_eq_zero.mp h0).symm
    ext i j
    have hij := hbil (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.transpose_apply, Matrix.mulVec_single, dotProduct_single] using hij.symm
  have hJx : J L * x.val = x.val.transpose * J L := by
    rw [← hsym, Matrix.transpose_mul, J_transpose_charTwo]
  have hxsq : x.val * x.val = 1 := by
    have h1 : J L * (x.val * x.val) = J L := by
      rw [← Matrix.mul_assoc, hJx, Matrix.mul_assoc, ← Matrix.mul_assoc, x.prop]
    have h2 := congrArg (fun M => J L * M) h1
    rw [← Matrix.mul_assoc, J_mul_J_charTwo, Matrix.one_mul] at h2
    exact h2
  have hcol (u v : Fin 4 → L) : sympForm v (x.val.mulVec u + u) = 0 := by
    let w : Fin 4 → L := (J L).mulVec u
    let E : Matrix (Fin 4) (Fin 4) L := Matrix.of fun a b => u a * w b
    have hT : (transvec u (1 : L)).val = 1 + E := by
      ext a b; simp [transvec_apply, Matrix.one_apply, E, w]
    have hExE : E * x.val * E = 0 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have h1 : ∀ k, (E * x.val) a k = u a * dotProduct w (fun r => x.val r k) := by
        intro k
        rw [Matrix.mul_apply, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [E, Matrix.of_apply]; ring
      have hsum : ∑ k : Fin 4, (E * x.val) a k * E k b =
          u a * w b * dotProduct w (x.val.mulVec u) := by
        simp_rw [h1, show ∀ k, E k b = u k * w b from fun _ => rfl]
        rw [dotProduct, Finset.mul_sum]
        simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hsum, dotProduct_J_mulVec_left, hquad x hx u, mul_zero]
    let y : Mat L := x * (transvec u 1 * x * (transvec u 1)⁻¹)
    have hyU : y ∈ U := U.mul_mem hx (hn.conj_mem x hx (transvec u 1))
    have hyval : y.val = 1 + x.val * E * x.val + E := by
      change (x * (transvec u 1 * x * (transvec u 1)⁻¹)).val = _
      rw [transvec_inv_charTwo]
      simp only [Mat.coe_mul, hT, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      have hzero : x.val * (E * (x.val * E)) = 0 := by
        rw [← Matrix.mul_assoc E x.val E, hExE, Matrix.mul_zero]
      rw [hzero, add_zero]
      have hx2E : x.val * (x.val * E) = E := by rw [← Matrix.mul_assoc, hxsq, Matrix.one_mul]
      rw [hxsq, hx2E]
    have hqy := hquad y hyU v
    rw [sympForm_eq_dot, hyval, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add] at hqy
    have ht1 : dotProduct v ((J L).mulVec v) = 0 := by
      rw [← sympForm_eq_dot, sympForm_self]
    have htE (z : Fin 4 → L) : dotProduct z ((J L).mulVec (E.mulVec z)) = (sympForm z u) ^ 2 := by
      have hEz : E.mulVec z = (dotProduct w z) • u := by
        ext a; rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [E, Matrix.of_apply]; ring
      rw [hEz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← sympForm_eq_dot, pow_two]
      congr 1
      rw [dotProduct_J_mulVec_left, sympForm_skew, CharTwo.neg_eq]
    have ht2 : dotProduct v ((J L).mulVec ((x.val * E * x.val).mulVec v)) =
        (sympForm v (x.val.mulVec u)) ^ 2 := by
      have h1 : (J L).mulVec ((x.val * E * x.val).mulVec v) =
          x.val.transpose.mulVec ((J L).mulVec (E.mulVec (x.val.mulVec v))) := by
        calc
          (J L).mulVec ((x.val * E * x.val).mulVec v)
              = ((J L * x.val) * (E * x.val)).mulVec v := by
                  rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
          _ = ((x.val.transpose * J L) * (E * x.val)).mulVec v := by rw [hJx]
          _ = x.val.transpose.mulVec ((J L).mulVec (E.mulVec (x.val.mulVec v))) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, htE (x.val.mulVec v)]
      congr 1
      calc
        sympForm (x.val.mulVec v) u
            = dotProduct (Matrix.vecMul v x.val.transpose) ((J L).mulVec u) := by
                rw [sympForm_eq_dot, Matrix.vecMul_transpose]
        _ = dotProduct v ((x.val.transpose * J L).mulVec u) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = sympForm v (x.val.mulVec u) := by
              rw [← hJx, ← Matrix.mulVec_mulVec, sympForm_eq_dot]
    rw [ht1, zero_add, ht2, htE v, ← CharTwo.add_sq] at hqy
    have hlin := eq_zero_of_pow_eq_zero hqy
    rwa [sympForm_add_right]
  apply Mat.ext
  intro i j
  have h := hcol (Pi.single j 1) (Pi.single (swap i) 1)
  rw [sympForm_eq_dot, Matrix.mulVec_add, Matrix.mulVec_mulVec, single_dotProduct, one_mul,
    Pi.add_apply] at h
  have hJ1 : ((J L).mulVec (Pi.single j (1 : L))) (swap i) = if i = j then 1 else 0 := by
    simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply,
      J_charTwo, swap_swap, eq_comm]
  have hJx1 : ((J L * x.val).mulVec (Pi.single j (1 : L))) (swap i) = x.val i j := by
    simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [J_charTwo, swap_swap, ite_eq_left rfl, one_mul]
    · intro k _ hki
      rw [J_charTwo, swap_swap, ite_eq_right hki, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hJx1, hJ1] at h
  rw [Mat.coe_one, Matrix.one_apply]
  exact CharTwo.add_eq_zero.mp h

end
end CharTwo.Sp4
