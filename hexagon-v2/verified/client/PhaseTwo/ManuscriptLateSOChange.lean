import PhaseTwo.ManuscriptLateSOTransvection

/-! # Corollary 12.4, the open orbit conditions

In odd dimension absorb the quadratic correction in the vector.
In even dimension prescribe the values of the quadratic form on
the new frame. The same transvection calculation works when the
alternating tensor on the list of columns is degenerate.
-/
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

theorem twice (s : Fin n → K) : s+s = 0 := funext fun _ => CharTwo.add_self_eq_zero _

theorem basis_change (ha : Alternating A) (hs : alt = false → s = 0)
    (hb : alt = true → b = 0) (u : Fin n → K) (hu : u ⬝ᵥ (b + A.mulVec s) ≠ 0) :
    ∃ (U : Small n K) (w : Fin n → K), IsUnit U.det ∧ U * A * U.transpose = A ∧
      w = U.transpose.mulVec u + s ∧ (alt = true → w = 0) ∧
      U.mulVec (b + A.mulVec w) = b := by
  cases alt
  · rw [hs rfl,Matrix.mulVec_zero,add_zero] at hu
    let c := (u ⬝ᵥ b)⁻¹
    refine ⟨transvection A u c,u,Matrix.isUnit_det_of_left_inverse (transvection_self ha u c),
      transvection_pair ha _ _,?_,by simp,?_⟩
    · rw [hs rfl,add_zero,transvection_dual ha,null_small ha,mul_zero,zero_smul,add_zero]
    rw [transvection_action,dotProduct_add,null_small ha,add_zero,show c * (u ⬝ᵥ b) = 1 from
      inv_mul_cancel₀ hu,one_smul,add_assoc,twice,add_zero]
  rw [hb rfl,zero_add] at hu
  let c := (u ⬝ᵥ A.mulVec s)⁻¹
  refine ⟨transvection A (u+s) c,0,Matrix.isUnit_det_of_left_inverse
    (transvection_self ha _ c),transvection_pair ha _ _,?_,fun _ => rfl,?_⟩
  · have h : s ⬝ᵥ A.mulVec u = u ⬝ᵥ A.mulVec s :=
      (pair_symm (small_symm ha) s u).trans (dotProduct_comm _ _)
    rw [transvection_dual ha,add_dotProduct,null_small ha,zero_add,h,
      show c * (u ⬝ᵥ A.mulVec s) = 1 from inv_mul_cancel₀ hu,one_smul,← add_assoc,
      twice,zero_add,twice]
  rw [hb rfl,Matrix.mulVec_zero,zero_add,Matrix.mulVec_zero]

theorem base_motion [IsAlgClosed K] (ha : Alternating A) (hs : alt = false → s = 0)
    (hb : alt = true → b = 0) {Y : Rect n K} (hy : Y.transpose * sympJ K n * Y = 0)
    (hd : IsUnit ((E n K).transpose * Y).det)
    (hq : quad (Y.mulVec (b + A.mulVec s)) ≠ 0) :
    ∃ (g : Sp.Mat n K) (w : Fin n → K) (U : Small n K),
      Special (lift alt g.val ((E n K).mulVec w)) ∧ g.val * baseFrame s = Y * U ∧
      U * A * U.transpose = A ∧ U.mulVec (b + A.mulVec w) = b ∧ (alt = true → w = 0) := by
  choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (quad (Y.col i)) (by decide : 0 < 2)
  have he (t) := q_combination hy (u := u) (fun i => (hu i).symm) t
  rw [he] at hq
  have hn : u ⬝ᵥ (b + A.mulVec s) ≠ 0 := fun h => hq (by rw [h,zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨U,w,hi,hA,hw,hv,hb'⟩ := basis_change ha hs hb u hn
  have hm : (Y*U).transpose * sympJ K n * (Y*U) = 0 := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc U.transpose,Matrix.mul_assoc U.transpose,
      ← Matrix.mul_assoc _ Y U,
      hy,Matrix.zero_mul,Matrix.mul_zero]
  have hp : IsUnit ((E n K).transpose * (Y*U)).det := by
    rw [← Matrix.mul_assoc,Matrix.det_mul]
    exact hd.mul hi
  have hq' (i : Fin n) : quad ((Y*U).col i) + s i ^ 2 = w i ^ 2 := by
    rw [show (Y*U).col i = Y.mulVec (U.col i) from rfl,he,hw,Pi.add_apply,CharTwo.add_sq,
      dotProduct_comm]
    rfl
  obtain ⟨g,hg,hg'⟩ := frame_map hm hp hq' hv
  exact ⟨g,w,U,hg,hg',hA,hb',hv⟩

end
end PhaseTwo.ManuscriptLate.SO
