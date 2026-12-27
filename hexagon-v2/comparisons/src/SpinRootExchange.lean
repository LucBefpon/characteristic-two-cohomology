import SpinRootOperator

/-!
# Scaled exchange of two spinor basis vectors
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford
variable {i j : Fin n} {b c : Bool}

def turn (i j : Fin n) (x : Bits n) := flip j (flip i x)

theorem turn₁ (h : i ≠ j) (x : Bits n) : turn i j x i = !(x i) := by
  rw [turn,flip_away h,flip_here]

theorem turn₂ (h : i ≠ j) (x : Bits n) : turn i j x j = !(x j) := by
  rw [turn,flip_here,flip_away h.symm]

theorem turn_turn (h : i ≠ j) (x : Bits n) : turn i j (turn i j x) = x := by
  rw [turn,turn,flip_comm h (flip i _),Clifford.flip_flip,Clifford.flip_flip]

theorem root_apply (i j : Fin n) (b c : Bool) (s : R) (M : Mat n R) (x y : Bits n) :
    (root i j b c s * M) x y =
      M x y + if x i = b ∧ flip i x j = c then s * M (turn i j x) y else 0 := by
  rw [root,add_mul,one_mul,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,nil,mul_assoc,gamma_mul,gamma_mul]
  unfold turn
  by_cases hi : x i = b <;> by_cases hj : flip i x j = c <;> simp [hi,hj]

def exchange (i j : Fin n) (b c : Bool) (r : Rˣ) : Mat n R :=
  root i j b c r.val * (root i j (!b) (!c) (↑(r⁻¹) : R) * root i j b c r.val)

def factor (i j : Fin n) (b c : Bool) (r : Rˣ) (x : Bits n) : Rˣ :=
  if x i = b ∧ x j = c then r else if x i = !b ∧ x j = !c then r⁻¹ else 1

theorem root_row (h : i ≠ j) (b c : Bool) (s : R) (M : Mat n R) (x y : Bits n) :
    (root i j b c s * M) x y =
      M x y + if x i = b ∧ x j = c then s * M (turn i j x) y else 0 := by
  rw [root_apply,flip_away h.symm]

variable [CharP R 2]

theorem exchange_row (h : i ≠ j) (b c : Bool) (r : Rˣ) (M : Mat n R) (x y : Bits n) :
    (exchange i j b c r * M) x y =
      if x i = b ∧ x j = c then r.val * M (turn i j x) y
      else if x i = !b ∧ x j = !c then (↑(r⁻¹) : R) * M (turn i j x) y else M x y := by
  simp only [exchange,mul_assoc,root_row h,turn₁ h,turn₂ h,turn_turn h]
  rcases Bool.eq_or_eq_not (x i) b with hi|hi <;>
    rcases Bool.eq_or_eq_not (x j) c with hj|hj <;>
    simp [hi,hj,mul_add,← mul_assoc,add_left_comm,add_comm]

theorem exchange_scaled (h : i ≠ j) (b c : Bool) (r : Rˣ) :
    exchange i j b c r =
      Matrix.diagonal (fun x => (factor i j b c r x).val) * exchange i j b c 1 := by
  ext x y
  rw [Matrix.diagonal_mul]
  conv => lhs; rw [← mul_one (exchange _ _ _ _ _),exchange_row h]
  conv => rhs; rhs; rw [← mul_one (exchange _ _ _ _ _),exchange_row h]
  unfold factor
  split_ifs <;> simp

omit [CharP R 2] in
theorem factor_scale (h : i ≠ j) (b c : Bool) (r : Rˣ) (s : R) :
    let D := Matrix.diagonal (fun x => (factor i j b c r x).val)
    D * root i j b c s = root i j b c (r.val^2 * s) * D := by
  intro D
  rw [root,root,mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc]
  congr 1
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul,D,Matrix.diagonal_mul,Matrix.mul_diagonal,
    nil,gamma_mul]
  simp only [gamma,Matrix.of_apply,flip_away h.symm]
  by_cases h₁ : x i = b
  · by_cases h₂ : x j = c
    · by_cases hx : turn i j x = y
      · subst y
        simp [factor,h₁,h₂,turn₁ h,turn₂ h,show flip j (flip i x) = turn i j x from rfl,
          sq,mul_right_comm _ s]
        exact mul_comm _ _
      simp only [turn] at hx
      simp [h₁,h₂,hx]
    simp [h₂]
  simp [h₁]

#print axioms exchange_scaled

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
