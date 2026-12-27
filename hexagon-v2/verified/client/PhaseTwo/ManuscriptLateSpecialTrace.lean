import CharTwo.VertexMatrixConeDerivative

/-! # Theorem 12.6, trace obstruction on the special linear group

Every square-one matrix on a reduced characteristic-two algebra has
the trace of the identity. A diagonal determinant-one point over two
independent dual numbers violates the trace identity in sizes at least three.
-/
namespace PhaseTwo.ManuscriptLate.Special
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (K : Type) [Field K] [CharP K 2]
  {R : Type} [CommRing R] [Algebra K R] {m : ℕ}

include K in
theorem trace_square (Y : Matrix (Fin m) (Fin m) R) :
    (Y * Y).trace = Y.trace * Y.trace := by
  let e (p : Fin m × Fin m) := Y p.1 p.2 * Y p.2 p.1 - Y p.1 p.1 * Y p.2 p.2
  have h : ∑ p, e p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ _
      have he : e (i,j).swap = e (i,j) := by
        simp only [e,Prod.swap]
        rw [mul_comm (Y j i),mul_comm (Y j j)]
      rw [he,twice K]
    · rintro ⟨i,j⟩ _ h he
      have hh : j = i := congrArg Prod.fst he
      subst j
      exact h (sub_self _)
    · exact fun _ _ => Finset.mem_univ _
    · exact fun _ _ => rfl
  simp only [e,Finset.sum_sub_distrib,sub_eq_zero,Fintype.sum_prod_type] at h
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  exact h.trans Finset.sum_comm

include K in
theorem trace_eq [IsReduced R] (Y : Matrix (Fin m) (Fin m) R) (hY : Y * Y = 1) :
    Y.trace = (1 : Matrix (Fin m) (Fin m) R).trace := by
  let Z := Y - 1
  have hZ : Z * Z = 0 := by
    unfold Z
    rw [sub_mul,mul_sub,mul_sub,hY,one_mul,mul_one,mul_one]
    apply sub_eq_zero.mpr
    have ha : -Y = Y := neg_eq_of_add_eq_zero_left (twice K _)
    have hb : -(1 : Matrix (Fin m) (Fin m) R) = 1 := neg_eq_of_add_eq_zero_left (twice K _)
    rw [sub_eq_add_neg,sub_eq_add_neg,ha,hb,add_comm]
  have hz : Z.trace = 0 := IsNilpotent.eq_zero
    ⟨2,by rw [pow_two,← trace_square K,hZ,Matrix.trace_zero]⟩
  rwa [show Z = Y - 1 from rfl,Matrix.trace_sub,sub_eq_zero] at hz

omit [CharP K 2] in
private theorem mixed :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (a b : R),
      a * a = 0 ∧ b * b = 0 ∧ a * b ≠ 0 := by
  let D := Trunc K 2
  let R := Trunc D 2
  let a := constant K D (epsilon K)
  let b := epsilon D
  refine ⟨R,inferInstance,inferInstance,a,b,?_,epsilon_square _,?_⟩
  · rw [show a = constant K D (epsilon K) from rfl,← map_mul,epsilon_square,map_zero]
  intro he
  have hs (S : Type) [CommRing S] [Algebra K S] : slope K S (epsilon S) = 1 := by
    change slope K S (cut K 2 Polynomial.X) = 1
    rw [slope_cut,Polynomial.coeff_X_one]
  have h := congrArg (slope K D) he
  rw [DualTest.slope_mul,show b = epsilon D from rfl,hs,show a = constant K D (epsilon K) from rfl,
    slope_constant,DualTest.origin_constant,mul_one,mul_zero,add_zero,map_zero] at h
  have hh := congrArg (slope K K) h
  rw [hs,map_zero] at hh
  exact one_ne_zero hh

theorem diagonal_test (hm : 3 ≤ m) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Y : Matrix (Fin m) (Fin m) R),
      Y.det = 1 ∧ Y * Y = 1 ∧ Y.trace ≠ (1 : Matrix (Fin m) (Fin m) R).trace := by
  obtain ⟨R,_,_,a,b,ha,hb,hab⟩ := mixed K
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hn
  subst m
  let s := 1 + a
  let t := 1 + b
  have hs : s * s = 1 := by
    unfold s
    rw [add_mul,one_mul,mul_add,mul_one,ha,add_zero,add_assoc,twice K,add_zero]
  have ht : t * t = 1 := by
    unfold t
    rw [add_mul,one_mul,mul_add,mul_one,hb,add_zero,add_assoc,twice K,add_zero]
  let u : Fin (n+3) → R := Fin.cons s (Fin.cons t (Fin.cons (s*t) (fun _ => 1)))
  refine ⟨R,inferInstance,inferInstance,Matrix.diagonal u,?_,?_,?_⟩
  · rw [Matrix.det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ,Finset.prod_const_one,mul_one]
    rw [← mul_assoc,mul_mul_mul_comm,hs,ht,one_mul]
  · rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun _ => ?_) k) j) i
    · exact hs
    · exact ht
    · change s * t * (s * t) = 1
      rw [mul_mul_mul_comm,hs,ht,one_mul]
    · exact one_mul _
  · rw [Matrix.trace_diagonal,← Matrix.diagonal_one,Matrix.trace_diagonal]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ (fun _ : Fin (n+3) => (1 : R)),
      Fin.sum_univ_succ (fun _ : Fin (n+2) => (1 : R)),
      Fin.sum_univ_succ (fun _ : Fin (n+1) => (1 : R))]
    simp only [u,Fin.cons_zero,Fin.cons_succ]
    intro h
    have he (z : R) : s + (t + (s*t + z)) =
        1 + (1 + (1 + z)) + ((a+a) + (b+b) + a*b) := by unfold s t; ring
    rw [he,twice K,twice K,zero_add,zero_add,add_eq_left] at h
    exact hab h

end
end PhaseTwo.ManuscriptLate.Special
