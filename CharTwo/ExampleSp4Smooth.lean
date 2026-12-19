import CharTwo.ExampleSp4Coordinates

/-!
# Smoothness of `Sp₄` via symplectic lifting across square-zero kernels

Given a surjective `K`-algebra map `p : R →ₐ[K] S` with square-zero kernel and
`x ∈ Sp₄(S)`, lift `x` entrywise to `G : Matrix (Fin 4) (Fin 4) R`. The error
`E = Gᵀ J G - J` has entries in `ker p` and is alternating (`Eᵀ = -E`, zero
diagonal). Writing `E = A - Aᵀ` with `A` strictly upper triangular and setting
`G' = G * (1 + J * A)` gives `(G')ᵀ J G' = J` over every commutative ring `R`,
without dividing by `2`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem lift_matrix (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hz : ∀ x y, p x = 0 → p y = 0 → x * y = 0) (x : Mat S) :
    ∃ y : Mat R, Mat.map p.toRingHom y = x := by
  choose M hM using fun i j : Fin 4 => hp (x.val i j)
  let G : Matrix (Fin 4) (Fin 4) R := Matrix.of M
  have hGp : p.toRingHom.mapMatrix G = x.val := by
    ext i j; exact hM i j
  let E : Matrix (Fin 4) (Fin 4) R := G.transpose * J R * G - J R
  have hEp : ∀ i j, p (E i j) = 0 := by
    intro i j
    have hm : p.toRingHom.mapMatrix E = 0 := by
      rw [map_sub, map_mul, map_mul, Mat.mapMatrix_transpose, hGp, map_J, x.prop, sub_self]
    exact congrArg (fun N : Matrix (Fin 4) (Fin 4) S => N i j) hm
  have hE_diag (i : Fin 4) : E i i = 0 := by
    simp only [E, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, J]
    fin_cases i <;> simp <;> ring
  have hE_skew (i j : Fin 4) : E j i = -E i j := by
    have ht : E.transpose = -E := by
      simp only [E, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        J_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_sub]
      abel
    exact congrArg (fun N : Matrix (Fin 4) (Fin 4) R => N i j) ht
  let A : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j => if i < j then E i j else 0
  have hAp : ∀ i j, p (A i j) = 0 := by
    intro i j
    change p (if i < j then E i j else 0) = 0
    split_ifs
    · exact hEp i j
    · exact map_zero p
  have hA_diff : A - A.transpose = E := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.transpose_apply, A, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt), sub_zero]
    · rw [ite_eq_right (lt_irrefl i), sub_self, hE_diag]
    · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, zero_sub, hE_skew, neg_neg]
  have hmul_zero (X Y : Matrix (Fin 4) (Fin 4) R)
      (hX : ∀ i j, p (X i j) = 0) (hY : ∀ i j, p (Y i j) = 0) : X * Y = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => hz _ _ (hX i k) (hY k j)
  have hJAp : ∀ i j, p ((J R * A) i j) = 0 := by
    intro i j
    rw [Matrix.mul_apply, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, hAp k j, mul_zero]
  have hAtJp : ∀ i j, p ((A.transpose * J R) i j) = 0 := by
    intro i j
    rw [Matrix.mul_apply, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, Matrix.transpose_apply, hAp k i, zero_mul]
  let G' : Matrix (Fin 4) (Fin 4) R := G * (1 + J R * A)
  have hsymp : G'.transpose * J R * G' = J R := by
    have hGtJG : G.transpose * J R * G = J R + E := by simp [E]
    have h1 : G'.transpose * J R * G' =
        (1 - A.transpose * J R) * (J R + E) * (1 + J R * A) := by
      have htr : (1 + J R * A).transpose = 1 - A.transpose * J R := by
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, J_transpose,
          Matrix.mul_neg, ← sub_eq_add_neg]
      calc
        G'.transpose * J R * G'
            = (1 + J R * A).transpose * (G.transpose * J R * G) * (1 + J R * A) := by
                simp only [G', Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (1 - A.transpose * J R) * (J R + E) * (1 + J R * A) := by rw [htr, hGtJG]
    have hAtJE : (A.transpose * J R) * E = 0 := hmul_zero _ _ hAtJp hEp
    have hEJA : E * (J R * A) = 0 := hmul_zero _ _ hEp hJAp
    have hAtJ_J_JA : (A.transpose * J R) * J R * (J R * A) = 0 := by
      have h : ∀ i j, p (((A.transpose * J R) * J R) i j) = 0 := by
        intro i j
        rw [Matrix.mul_apply, map_sum]
        exact Finset.sum_eq_zero fun k _ => by rw [map_mul, hAtJp i k, zero_mul]
      exact hmul_zero _ _ h hJAp
    have h2 : (1 - A.transpose * J R) * (J R + E) = J R + E - A.transpose * J R * J R := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hAtJE, add_zero]
    rw [h1, h2, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.add_mul, hEJA, add_zero,
      hAtJ_J_JA, sub_zero]
    rw [← Matrix.mul_assoc (J R) (J R) A, Matrix.mul_assoc A.transpose (J R) (J R), J_mul_J,
      Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one]
    have hsub : J R + E - -A.transpose + -A = J R + (E - (A - A.transpose)) := by abel
    rw [hsub, hA_diff, sub_self, add_zero]
  refine ⟨⟨G', hsymp⟩, Mat.ext fun i j => ?_⟩
  change p (G' i j) = x.val i j
  have hG'p : p.toRingHom.mapMatrix G' = x.val := by
    have hJA0 : p.toRingHom.mapMatrix (J R * A) = 0 := by
      ext a b; exact hJAp a b
    rw [map_mul, hGp, map_add, hJA0, add_zero, map_one, Matrix.mul_one]
  exact congrArg (fun N : Matrix (Fin 4) (Fin 4) S => N i j) hG'p

theorem smooth (K : Type) [Field K] : (matrices K).Smooth :=
  fun p hp hz x => lift_matrix p hp hz x

end
end CharTwo.Sp4
