import PhaseTwo.ManuscriptLateSmallOrbit

/-! # Corollary 12.4, determinants and Pfaffians in the exceptional isomorphisms -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

theorem determinant_square (g : Sp.Mat n R) : g.val.det ^ 2 = 1 := by
  have h := congrArg Matrix.det g.property
  have hj := congrArg Matrix.det (Sp.square R n)
  rw [Matrix.det_mul,Matrix.det_one] at hj
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at h
  calc
    _ = g.val.det * (sympJ R n).det * g.val.det * (sympJ R n).det := by
      rw [mul_right_comm _ (sympJ R n).det, mul_assoc,hj,mul_one,pow_two]
    _ = _ := by rw [h,hj]

theorem tail_one (v : Tail false → R) : ∑ i, v i = v ⟨0,by decide⟩ := Fin.sum_univ_one v
theorem tail_zero (v : Tail true → R) : ∑ i, v i = 0 := Fin.sum_univ_zero v

variable [CharP R 2]
theorem determinant₃ (x : Space 1 false R) : (three x).det = SO.form x := by
  rw [show (three x).det = _ from Matrix.det_fin_two (three x),CharTwo.sub_eq_add]
  simp only [SO.form,SO.quad,Fin.sum_univ_one,tail_one]
  rw [pow_two]
  rfl

theorem determinant₄ (x : Space 2 true R) : (four x).det = SO.form x := by
  rw [show (four x).det = _ from Matrix.det_fin_two (four x),CharTwo.sub_eq_add]
  simp only [SO.form,SO.quad,Fin.sum_univ_two,tail_zero,add_zero]
  rfl

theorem determinant₅ (x : Space 2 false R) : (five x).det = SO.form x ^ 2 := by
  rw [show (five x).det = _ from Matrix.det_succ_row_zero (n := 3) (five x),
    Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,CharTwo.neg_eq,CharTwo.sub_eq_add,
    one_pow,one_mul,SO.form,SO.quad,Fin.sum_univ_two,tail_one]
  let a := x (.inl 0)
  let b := x (.inl 1)
  let c := x (.inl 2)
  let d := x (.inl 3)
  let t := x (.inr ⟨0,by decide⟩)
  change 0 * _ + t * (t * 0 * 0 + t * t * t + d * a * 0 + d * t * c + b * a * t + b * 0 * c) +
    a * (t * d * 0 + t * t * b + 0 * a * 0 + 0 * t * c + b * a * b + b * d * c) +
    c * (t * d * t + t * 0 * b + 0 * a * t + 0 * 0 * c + d * a * b + d * d * c) =
      (a*b+c*d+t^2)^2
  rw [zero_mul,zero_add,CharTwo.add_sq,CharTwo.add_sq]
  ring_nf
  simp

end
end PhaseTwo.ManuscriptLate.Small
