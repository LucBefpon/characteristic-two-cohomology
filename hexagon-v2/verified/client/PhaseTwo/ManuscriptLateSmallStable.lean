import PhaseTwo.ManuscriptLateSmallEmbeddings

/-! # Corollary 12.4, stability under the tensor actions on all test algebras -/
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

theorem congruence (X : M 2 R) (x : Space 2 false R) :
    let B := X.transpose * sympJ R 2 * X
    let P := X * five x * X.transpose
    P 0 1 + P 2 3 =
      (B 0 1 + B 2 3) * x (.inr ⟨0,by decide⟩) +
      B 0 2 * x (.inl 0) + B 1 3 * x (.inl 1) +
      B 0 3 * x (.inl 2) + B 1 2 * x (.inl 3) := by
  dsimp only
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_four]
  simp [J₄,five,primitive]
  ring

theorem symmetric {P : M s R} (g h : M s R) (hs : P.transpose = P) :
    (g * P * h.transpose).transpose = h * P * g.transpose := by
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hs,← mul_assoc]

variable [CharP R 2]
theorem stable₃ (g : Sp.Mat 1 R) : (E₃ R).Stable g g := by
  intro x
  let P := g.val * three x * g.val.transpose
  have h : P.transpose = P := by
    apply symmetric
    ext i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨Sum.elim (fun i => P i i) (fun _ => P 0 1),?_⟩
  change three _ = P
  ext i j
  change Fin 2 at i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · change P 0 1 = P 1 0
    exact congrArg (fun m : M 1 R => m 1 0) h
  rfl

theorem stable₄ (g h : Sp.Mat 1 R) : (E₄ R).Stable g h := by
  intro x
  let P := g.val * four x * h.val.transpose
  refine ⟨Sum.elim ![P 0 0,P 1 1,P 0 1,P 1 0] Fin.elim0,?_⟩
  change four _ = P
  ext i j
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;> rfl

theorem stable₅ (g : Sp.Mat 2 R) : (E₅ R).Stable g g := by
  intro x
  let P := g.val * five x * g.val.transpose
  have ha : Pf.Alternating (five x) := alternating _ _ _ _ _
  have hs : P.transpose = P := symmetric _ _ ha.transpose
  have hd : P.diag = 0 := by
    have h := Pf.diag_product ha.transpose g.val
    rw [show (five x).diag = 0 from funext ha.diag,Matrix.mulVec_zero] at h
    exact h
  have he : P 0 1 = P 2 3 := by
    have h := congruence g.val x
    dsimp only at h
    rw [g.property] at h
    apply CharTwo.add_eq_zero.mp
    exact h.trans (by simp [J₄])
  have hh (i j) : P j i = P i j := congrArg (fun m : M 2 R => m i j) hs
  have hz (i) : P i i = 0 := congrFun hd i
  refine ⟨Sum.elim ![P 0 2,P 1 3,P 0 3,P 1 2] (fun _ => P 0 1),?_⟩
  change five _ = P
  ext i j
  change Fin 4 at i j
  fin_cases i <;> fin_cases j <;>
    simp [five,primitive,hz,hh 0 1,hh 0 2,hh 0 3,hh 1 2,hh 1 3,hh 2 3,he]

end
end PhaseTwo.ManuscriptLate.Small
