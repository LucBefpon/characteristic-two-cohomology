import PhaseTwo.ManuscriptLateExteriorLine

/-! # Proposition 12.1, the divided contraction identities

For decomposable two-forms pᵢ with zero sum, the product ∏(1+pᵢ)
has zero contraction by every coordinate. Its constant coefficient
is one. This proves all divided identities at once.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass

namespace Grass
variable [CharP R 2]

omit [CharP R 2] in
theorem lower_add (i : α) (x y : Grass α R) :
    lower i (x+y) = lower i x + lower i y := by
  ext s
  simp only [lower_apply,plus]
  split <;> simp

omit [CharP R 2] in
theorem lower_zero (i : α) : lower i (0 : Grass α R) = 0 := by
  ext s
  simp [lower_apply,zero]

omit [CharP R 2] in
theorem const_of_lower (x : Grass α R) (h : ∀ i, lower i x = 0) (h0 : x.atSet ∅ = 1) :
    x = 1 := by
  ext s
  rw [unit]
  by_cases hs : s = ∅
  · rwa [ite_eq_left hs,hs]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
  have he := congrArg (fun a : Grass α R => a.atSet (s.erase i)) (h i)
  rw [lower_apply,ite_eq_right (notMem_erase _ _),insert_erase hi,zero] at he
  rw [ite_eq_right hs,he]

omit [CharP R 2] in
theorem at_empty (x y : Grass α R) : (x*y).atSet ∅ = x.atSet ∅ * y.atSet ∅ := by
  simp [product]

def pair (f g : α → R) : Grass α R := line f * line g

theorem pair_square (f g : α → R) : pair f g * pair f g = 0 := by
  rw [pair,mul_mul_mul_comm,line_square,zero_mul]

theorem lower_pair (i : α) (f g : α → R) (x : Grass α R) :
    lower i (pair f g * x) =
      (C (f i) * line g + C (g i) * line f) * x + pair f g * lower i x := by
  rw [pair,mul_assoc,lower_line,lower_line]
  ring

theorem lower_factor (i : α) (f g : α → R) (x : Grass α R) :
    lower i ((1+pair f g)*x) =
      lower i (pair f g) * ((1+pair f g)*x) + (1+pair f g) * lower i x := by
  have hh : lower i (pair f g) = C (f i) * line g + C (g i) * line f := by
    simpa only [mul_one,lower_one,mul_zero,add_zero] using lower_pair i f g 1
  have hz : lower i (pair f g) * pair f g = 0 := by
    rw [hh,pair,add_mul,mul_assoc,mul_left_comm (line g),line_square,mul_zero,mul_zero,
      mul_assoc,← mul_assoc (line f),line_square,zero_mul,mul_zero,add_zero]
  rw [← mul_assoc (lower i (pair f g)),mul_add,hz,mul_one,add_zero,hh,add_mul,one_mul,
    lower_add,lower_pair,add_mul (1 : Grass α R),one_mul]
  abel

variable (f g : ι → α → R)

theorem lower_factors (s : Finset ι) (i : α) :
    lower i (∏ k ∈ s, (1 + pair (f k) (g k))) =
      lower i (∑ k ∈ s, pair (f k) (g k)) * ∏ k ∈ s, (1 + pair (f k) (g k)) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,lower_one,lower_zero,zero_mul]
  | insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,lower_factor,ih,lower_add]
    ring

omit [CharP R 2] in
theorem factors_empty (s : Finset ι) :
    (∏ k ∈ s, (1 + pair (f k) (g k))).atSet ∅ = 1 := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,unit,ite_eq_left rfl]
  | insert j s hj ih =>
    rw [prod_insert hj,at_empty,ih,plus,pair,at_empty]
    simp [unit,line_apply]

theorem factors_one (s : Finset ι) (h : ∑ k ∈ s, pair (f k) (g k) = 0) :
    ∏ k ∈ s, (1 + pair (f k) (g k)) = 1 := by
  apply const_of_lower _ _ (factors_empty f g s)
  intro i
  rw [lower_factors,h,lower_zero,zero_mul]

theorem factors_complement [Fintype ι] (h : ∑ k, pair (f k) (g k) = 0) (s : Finset ι) :
    ∏ k ∈ s, (1 + pair (f k) (g k)) = ∏ k ∈ sᶜ, (1 + pair (f k) (g k)) := by
  have ht (k) : (1+pair (f k) (g k)) * (1+pair (f k) (g k)) = 1 := by
    rw [add_mul,one_mul,mul_add,mul_one,pair_square,add_zero,add_assoc,add_self,add_zero]
  have hx := factors_one f g univ h
  rw [← prod_mul_prod_compl s] at hx
  let x := ∏ k ∈ s, (1 + pair (f k) (g k))
  let y := ∏ k ∈ sᶜ, (1 + pair (f k) (g k))
  have he : x*x = 1 := by
    unfold x
    rw [← prod_mul_distrib]
    simp only [ht,prod_const_one]
  change x*y = 1 at hx
  change x = y
  calc
    x = x * (x*y) := by rw [hx,mul_one]
    _ = y := by rw [← mul_assoc,he,one_mul]

end Grass
end
end PhaseTwo.ManuscriptLate.Minors
