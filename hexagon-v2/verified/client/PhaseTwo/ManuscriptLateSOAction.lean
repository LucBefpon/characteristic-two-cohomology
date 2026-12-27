import PhaseTwo.ManuscriptLateSOChange

/-! # Corollary 12.4, conjugation of ordinary orthogonal Lie operators -/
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
variable [CharP K 2] {A : Small n K} {s b : Fin n → K}

theorem transform (g : Sp.Mat n R) (a : Vec n R)
    (ha : Alternating P) (v : Vec n R) (alt : Bool) :
    lift alt g.val a * operator alt P v =
      operator alt (g.val * P * g.val.transpose) (g.val.mulVec (v + P.mulVec a)) *
        lift alt g.val a := by
  have he (x : Vec n R) :
      g.val.transpose.mulVec ((sympJ R n).mulVec (g.val.mulVec x)) = (sympJ R n).mulVec x := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,g.property]
  have hd (x y : Vec n R) :
      g.val.mulVec y ⬝ᵥ (sympJ R n).mulVec (g.val.mulVec x) = y ⬝ᵥ (sympJ R n).mulVec x := by
    rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,he,dotProduct_comm]
  have hx (x : Space n alt R) :
      (lift alt g.val a).mulVec x ∘ Sum.inl = g.val.mulVec (x ∘ Sum.inl) := by
    rw [lift_action]
    rfl
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : Space n alt R := Pi.single i 1
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  funext j
  cases j with
  | inl j =>
    have ht : (lift alt g.val a).mulVec ((operator alt P v).mulVec x) ∘ Sum.inl =
        (operator alt (g.val * P * g.val.transpose)
          (g.val.mulVec (v + P.mulVec a))).mulVec ((lift alt g.val a).mulVec x) ∘ Sum.inl := by
      rw [hx,operator_left,operator_left,hx,← Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec]
    exact congrFun ht j
  | inr j =>
    rw [operator_right,hx,hd,add_dotProduct,lift_action,Sum.elim_inr,operator_left,
      operator_right,add_comm,Matrix.dotProduct_mulVec a P,← Matrix.mulVec_transpose P a,ha.transpose]

def tensor (Y : Rect n K) (A : Small n K) := Y * A * Y.transpose

theorem tensor_alt (Y : Rect n K) (ha : Alternating A) : Alternating (tensor Y A) := by
  have ht : (tensor Y A).transpose = tensor Y A := by
    rw [tensor,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      small_symm ha,← Matrix.mul_assoc]
  refine ⟨fun i j => congrArg (fun m => m j i) ht,fun i => ?_⟩
  rw [tensor,Matrix.mul_assoc]
  exact null_small ha (Y i)

omit [CharP K 2] in
theorem transport_tensor {Y Z : Rect n K} (g : Sp.Mat n K) {U : Small n K}
    (he : g.val * Z = Y * U) (hA : U * A * U.transpose = A) :
    g.val * tensor Z A * g.val.transpose = tensor Y A := by
  rw [tensor,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc,← Matrix.transpose_mul,
    he,Matrix.transpose_mul]
  calc
    _ = Y * (U * A * U.transpose) * Y.transpose := by simp only [Matrix.mul_assoc]
    _ = tensor Y A := by rw [hA]; rfl

omit [CharP K 2] in
theorem transport_vec {Y : Rect n K} (g : Sp.Mat n K) {U : Small n K} {w : Fin n → K}
    (he : g.val * baseFrame s = Y * U) (hb : U.mulVec (b + A.mulVec w) = b) :
    g.val.mulVec ((baseFrame s).mulVec b +
      (tensor (baseFrame s) A).mulVec ((E n K).mulVec w)) = Y.mulVec b := by
  rw [tensor,← Matrix.mulVec_mulVec,base_dual,← Matrix.mulVec_mulVec,← Matrix.mulVec_add,
    Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec,hb]

theorem open_orbit [IsAlgClosed K] (ha : Alternating A) (hs : alt = false → s = 0)
    (hb : alt = true → b = 0) {Y : Rect n K} (hy : Y.transpose * sympJ K n * Y = 0)
    (hd : IsUnit ((E n K).transpose * Y).det)
    (hq : quad (Y.mulVec (b + A.mulVec s)) ≠ 0) :
    ∃ h : End n alt K, Special h ∧
      h * operator alt (tensor (baseFrame s) A) ((baseFrame s).mulVec b) =
        operator alt (tensor Y A) (Y.mulVec b) * h := by
  obtain ⟨g,w,U,hg,he,hA,hb',_⟩ := base_motion ha hs hb hy hd hq
  exact ⟨_,hg,by rw [transform g _ (tensor_alt _ ha),transport_tensor g he hA,
    transport_vec g he hb']⟩

end
end PhaseTwo.ManuscriptLate.SO
