import PhaseTwo.ManuscriptLateSOSpecial

/-! # Corollary 12.4, mapping a reference isotropic frame to the open chart -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select)
variable {A B C : Small n R} {s : Fin n → R}

def baseFrame (s : Fin n → R) := E n R + F n R * Matrix.diagonal (fun i => s i ^ 2)

theorem base_top (s : Fin n → R) : (E n R).transpose * baseFrame s = 1 := by
  rw [baseFrame,Matrix.mul_add,ee,← Matrix.mul_assoc,ef,Matrix.zero_mul,add_zero]

theorem base_low (s : Fin n → R) : (F n R).transpose * baseFrame s =
    Matrix.diagonal (fun i => s i ^ 2) := by
  rw [baseFrame,Matrix.mul_add,fe,← Matrix.mul_assoc,ff,Matrix.one_mul,zero_add]

theorem base_quad (s : Fin n → R) (i : Fin n) : quad ((baseFrame s).col i) = s i ^ 2 := by
  rw [q_columns,base_top,base_low]
  simp [dotProduct,Matrix.col_apply,Matrix.one_apply,ite_mul]

theorem base_dual (s w : Fin n → R) :
    (baseFrame s).transpose.mulVec ((E n R).mulVec w) = w := by
  have he := congrArg Matrix.transpose (base_top s)
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at he
  rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec]

theorem block_ext {Y Z : Rect n R}
    (he : (E n R).transpose * Y = (E n R).transpose * Z)
    (hf : (F n R).transpose * Y = (F n R).transpose * Z) : Y = Z := by
  calc
    Y = (1 : Mat n R) * Y := (Matrix.one_mul Y).symm
    _ = (1 : Mat n R) * Z := by
      rw [← split_id,Matrix.add_mul,Matrix.add_mul]
      simp only [Matrix.mul_assoc,he,hf]
    _ = Z := Matrix.one_mul Z

variable [CharP R 2]

theorem base_iso (s : Fin n → R) : (baseFrame s).transpose * sympJ R n * baseFrame s = 0 := by
  rw [on_columns,base_top,base_low,Matrix.transpose_one,Matrix.diagonal_transpose,
    Matrix.one_mul,Matrix.mul_one]
  exact Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _

theorem frame_symmetric {Y : Rect n R} (hy : Y.transpose * sympJ R n * Y = 0) :
    (((E n R).transpose * Y).transpose * ((F n R).transpose * Y)).transpose =
      ((E n R).transpose * Y).transpose * ((F n R).transpose * Y) := by
  rw [on_columns] at hy
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  exact add_left_cancel (hy.trans (show _ + _ = (0 : Small n R) from
    Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _).symm)

omit [CharP R 2] in
theorem frame_quad (Y : Rect n R) (i : Fin n) :
    (((E n R).transpose * Y).transpose * ((F n R).transpose * Y)) i i = quad (Y.col i) := by
  rw [q_columns]
  rfl

omit [CharP R 2] in
theorem frame_map [CharP K 2] {Y : Rect n K} {s w : Fin n → K}
    (hy : Y.transpose * sympJ K n * Y = 0) (hu : IsUnit ((E n K).transpose * Y).det)
    (hw : ∀ i, quad (Y.col i) + s i ^ 2 = w i ^ 2) (hv : alt = true → w = 0) :
    ∃ g : Sp.Mat n K, Special (lift alt g.val ((E n K).mulVec w)) ∧
      g.val * baseFrame s = Y := by
  let A := (E n K).transpose * Y
  let D := (F n K).transpose * Y
  let B := A.transpose⁻¹
  let C := A.transpose * D + Matrix.diagonal (fun i => s i ^ 2)
  have h : A.transpose * B = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact hu)
  have h' : B * A.transpose = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact hu)
  have hc : C.transpose = C := by
    have hf : (A.transpose * D).transpose = A.transpose * D := frame_symmetric hy
    rw [show C = _ from rfl,Matrix.transpose_add,hf,Matrix.diagonal_transpose]
  have hd (i) : C i i = w i ^ 2 := by
    unfold C
    rw [Matrix.add_apply,Matrix.diagonal_apply_eq]
    exact (congrArg (· + s i ^ 2) (frame_quad Y i)).trans (hw i)
  refine ⟨⟨parabolic A B C,parabolic_symp h hc⟩,special h hc hd hv,?_⟩
  change parabolic A B C * baseFrame s = Y
  apply block_ext
  · rw [← Matrix.mul_assoc,parabolic_top,Matrix.mul_assoc,base_top,Matrix.mul_one]
  rw [← Matrix.mul_assoc,parabolic_low,Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_assoc,
    base_top,base_low,Matrix.mul_one]
  have he (M : Small n K) : M+M = 0 := Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _
  rw [show C = _ from rfl,add_assoc,he,add_zero,← Matrix.mul_assoc,h',Matrix.one_mul]

end
end PhaseTwo.ManuscriptLate.SO
