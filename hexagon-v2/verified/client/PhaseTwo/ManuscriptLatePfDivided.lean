import PhaseTwo.ManuscriptLatePfSlice

/-! # Proposition 12.1, multiplying homogeneous Pfaffian vectors

A product of divided powers is either the next divided power or
zero in characteristic two. We only require that dichotomy.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable [CharP R 2]

theorem slice_mul (h : Alternating P) (a b : ℕ) :
    let x := slice a (vector P) * slice b (vector P)
    x = 0 ∨ x = slice (a+b) (vector P) := by
  match a,b with
  | 0,b => exact .inr (by rw [slice_zero,one_mul,zero_add])
  | a,0 => exact .inr (by rw [slice_zero,mul_one,add_zero])
  | 1,b => exact .inl (by rw [slice_one h,zero_mul])
  | a,1 => exact .inl (by rw [slice_one h,mul_zero])
  | a+2,b+2 =>
    have hh :
        let y := slice (a+2) (vector P) * slice b (vector P) +
          slice a (vector P) * slice (b+2) (vector P)
        y = 0 ∨ y = slice (a+b+2) (vector P) := by
      dsimp only
      rcases slice_mul h (a+2) b with h₁|h₁ <;>
        rcases slice_mul h a (b+2) with h₂|h₂ <;>
        rw [h₁,h₂] <;>
        simp [show a+2+b = a+b+2 by omega,← add_assoc,Grass.add_self]
    have hk (i : Letter n) (s : Col n) (hi : i ∉ s) :
        (slice (a+2) (vector P) * slice (b+2) (vector P)).atSet (insert i s) =
        (line (P i) * (slice (a+2) (vector P) * slice b (vector P) +
          slice a (vector P) * slice (b+2) (vector P))).atSet s := by
      rw [product_insert _ _ _ hi,diff_slice h,diff_slice h,mul_left_comm _ (line (P i)),
        mul_assoc (line (P i)),← mul_add]
    rcases hh with hz|he
    · left
      ext s
      rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · simp [at_empty,slice_apply,Grass.zero]
      rw [← insert_erase hi,hk _ _ (notMem_erase _ _),hz,mul_zero,Grass.zero,Grass.zero]
    right
    ext s
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp [at_empty,slice_apply]
    rw [← insert_erase hi,hk _ _ (notMem_erase _ _),he,← diff_slice h,
      lower_apply,ite_eq_right (notMem_erase _ _),show a+2+(b+2) = a+b+2+2 by omega]
termination_by a+b

def bundle (P : Mat n R) (v : Letter n → R) (odd : Bool) : Grass (Letter n) R :=
  if odd then line v * vector P else vector P

omit [CharP R 2] in
theorem even_bundle (P : Mat n R) (v : Letter n → R) : bundle P v false = vector P := rfl
omit [CharP R 2] in
theorem odd_bundle (P : Mat n R) (v : Letter n → R) :
    bundle P v true = line v * vector P := rfl

theorem slice_odd_even (h : Alternating P) (v : Letter n → R) (a b : ℕ) :
    let x := slice a (bundle P v true) * slice b (bundle P v false)
    x = 0 ∨ x = slice (a+b) (bundle P v true) := by
  dsimp only [even_bundle,odd_bundle]
  cases a with
  | zero => exact .inl (by rw [slice_line_zero,zero_mul])
  | succ a =>
    rw [slice_line,mul_assoc,show a+1+b = a+b+1 by omega,slice_line]
    rcases slice_mul h a b with h₁|h₁
    · exact .inl (by rw [h₁,mul_zero])
    exact .inr (by rw [h₁])

theorem slice_bundle (h : Alternating P) (v : Letter n → R) (a b : ℕ) (u w : Bool) :
    let x := slice a (bundle P v u) * slice b (bundle P v w)
    x = 0 ∨ ∃ t, x = slice (a+b) (bundle P v t) := by
  dsimp only
  cases u <;> cases w
  · exact (slice_mul h a b).imp_right fun he => ⟨false,he⟩
  · rw [mul_comm,add_comm]
    exact (slice_odd_even h v b a).imp_right fun he => ⟨true,he⟩
  · exact (slice_odd_even h v a b).imp_right fun he => ⟨true,he⟩
  left
  rw [odd_bundle]
  cases a with
  | zero => rw [slice_line_zero,zero_mul]
  | succ a =>
    cases b with
    | zero => rw [slice_line_zero,mul_zero]
    | succ b => rw [slice_line,slice_line,mul_mul_mul_comm,line_square,zero_mul]

end
end PhaseTwo.ManuscriptLate.Pf
