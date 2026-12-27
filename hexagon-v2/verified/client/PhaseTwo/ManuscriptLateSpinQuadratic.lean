import PhaseTwo.ManuscriptLateSpinDefect

/-! # Corollary 12.4, checking a lift to the quadratic isometry group on columns -/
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

theorem polar_invariant (g : Sp.Mat n R) (x y : Vec n R) :
    polar (g.val.mulVec x) (g.val.mulVec y) = polar x y := by
  have h := congrArg (fun M : Mat n R => x ⬝ᵥ M.mulVec y) g.property
  simp only [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec x g.val.transpose,
    Matrix.vecMul_transpose] at h
  exact h

theorem quad_single (i : Letter n) : quad (Pi.single i (1:R)) = 0 := by
  unfold quad
  apply sum_eq_zero
  intro j _
  by_cases h : e j = i
  · subst i
    simp [(e_ne_f j j).symm]
  simp [Pi.single_apply,h]

variable [CharP R 2]

theorem quad_columns (g : Sp.Mat n R) (w : Vec n R)
    (hw : ∀ i, quad (g.val.col i) = w i ^ 2) (x : Vec n R) :
    quad (g.val.mulVec x) = quad x + (w ⬝ᵥ x)^2 := by
  let U := {y : Vec n R | quad (g.val.mulVec y) = quad y + (w ⬝ᵥ y)^2}
  have h (s : Finset (Letter n)) : (∑ i ∈ s, x i • Pi.single i (1 : R)) ∈ U := by
    induction s using Finset.induction_on with
    | empty => simp [U,quad]
    | insert i s hi ih =>
      let y := ∑ j ∈ s, x j • Pi.single j (1 : R)
      have hy : quad (g.val.mulVec y) = quad y + (w ⬝ᵥ y)^2 := ih
      rw [sum_insert hi]
      change quad (g.val.mulVec (_ + y)) = quad (_ + y) + (w ⬝ᵥ (_+y))^2
      rw [Matrix.mulVec_add,quad_add,polar_invariant,hy,quad_add,dotProduct_add,
        CharTwo.add_sq,Matrix.mulVec_smul,quad_smul,quad_smul,Matrix.mulVec_single_one,
        hw,quad_single,dotProduct_smul,dotProduct_single_one,smul_eq_mul]
      ring
  have hx : ∑ i, x i • Pi.single i (1 : R) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  exact hx ▸ h univ

theorem lift_orthogonal (g : Sp.Mat n R) (w : Vec n R) (he : alt = true → w = 0)
    (hw : ∀ i, quad (g.val.col i) = w i ^ 2) :
    Orthogonal (lift alt g.val w) :=
  ⟨⟨lift_fixed _ _,lift_norm he (quad_columns g w hw)⟩,lift_unit g _ _⟩

end
end PhaseTwo.ManuscriptLate.SO
