import PhaseTwo.ManuscriptLateSOKato

/-! # Corollary 12.4, orthogonal Lie matrices in dimensions 2n and 2n+1

The last summand is zero-dimensional in the even case. The parameter
v then vanishes. Transpose gives the row carrying the final coordinate
of the operator.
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

abbrev Tail (alt : Bool) := Fin (if alt then 0 else 1)
abbrev Index (n : ℕ) (alt : Bool) := Letter n ⊕ Tail alt
abbrev End (n : ℕ) (alt : Bool) (R : Type) := Matrix (Index n alt) (Index n alt) R

def stack (alt : Bool) (P : Mat n R) (v : Letter n → R) : Matrix (Index n alt) (Letter n) R :=
  Matrix.of (Sum.elim P (fun _ => v))

def restrict (n : ℕ) (alt : Bool) (R : Type) [CommRing R] :
    Matrix (Letter n) (Index n alt) R :=
  Matrix.of (fun i => Sum.elim (sympJ R n i) (fun _ => 0))

def operator (alt : Bool) (P : Mat n R) (v : Letter n → R) : End n alt R :=
  stack alt P v * restrict n alt R

theorem restrict_stack (alt : Bool) (P : Mat n R) (v : Letter n → R) :
    restrict n alt R * stack alt P v = sympJ R n * P := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type,restrict,stack]
  rfl

theorem section_eq (n : ℕ) (alt : Bool) (R : Type) [CommRing R] :
    restrict n alt R * stack alt (sympJ R n) 0 = 1 := by
  rw [restrict_stack,Sp.square]

theorem blocks (alt : Bool) (P : Mat n R) (v : Letter n → R) :
    operator alt P v = Matrix.fromBlocks (P * sympJ R n) 0
      (Matrix.replicateRow (Tail alt) v * sympJ R n) 0 := by
  ext i j
  cases i <;> cases j <;> simp [operator,Matrix.mul_apply,stack,restrict] <;> rfl

theorem stack_product (ha : Alternating P) (v : Letter n → R) (alt : Bool) :
    stack alt P v * (sympJ R n * P) =
      stack alt (P * sympJ R n * P) ((P * sympJ R n).mulVec v) := by
  have he : (P * sympJ R n).mulVec v = Matrix.vecMul v (sympJ R n * P) := by
    rw [← Matrix.mulVec_transpose,Matrix.transpose_mul,ha.transpose,Sp.transpose]
  ext i j
  cases i with
  | inl a => rw [Matrix.mul_assoc P]; rfl
  | inr a => rw [he]; rfl

theorem stack_zero {Q : Mat n R} {w : Letter n → R} (h : alt = true → w = 0) :
    stack alt Q w = 0 ↔ Q = 0 ∧ w = 0 := by
  constructor
  · intro hz
    refine ⟨Matrix.ext fun i j => congrArg (fun m => m (.inl i) j) hz,?_⟩
    cases alt
    · exact funext fun i => congrArg (fun m => m (.inr ⟨0,by decide⟩) i) hz
    exact h rfl
  rintro ⟨rfl,rfl⟩
  ext i j
  cases i <;> rfl

theorem square_test (ha : Alternating P) (hv : alt = true → v = 0) :
    operator alt P v ^ 2 = 0 ↔ (P * sympJ R n).mulVec v = 0 ∧ P * sympJ R n * P = 0 := by
  let D := restrict n alt R
  let C := stack alt (sympJ R n) 0
  have h : operator alt P v ^ 2 =
      stack alt (P * sympJ R n * P) ((P * sympJ R n).mulVec v) * D := by
    rw [operator,pow_two,← Matrix.mul_assoc,Matrix.mul_assoc (stack _ _ _),restrict_stack,
      stack_product ha]
  rw [h,← and_comm,← stack_zero (alt := alt) (fun ht => by rw [hv ht,Matrix.mulVec_zero])]
  constructor
  · intro he
    have hh := congrArg (fun m : End n alt R => m * C) he
    simpa only [Matrix.mul_assoc,show D*C = 1 from section_eq _ _ _,Matrix.mul_one,
      Matrix.zero_mul] using hh
  intro he
  rw [he,Matrix.zero_mul]

end
end PhaseTwo.ManuscriptLate.SO
