import PhaseTwo.ManuscriptLateSymplectic

/-! # Proposition 12.1, squarefree coefficients

The coefficient of a product at a finite set is the sum over splittings
of that set. In characteristic two this realizes the exterior product
with no ordering choices. The algebra itself works over any base ring.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]

theorem split_comm (s : Finset α) (f : Finset α → Finset α → R) :
    (∑ a ∈ s.powerset, f a (s \ a)) = ∑ a ∈ s.powerset, f (s \ a) a := by
  apply sum_bij' (fun a _ => s \ a) (fun a _ => s \ a)
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  intro a ha
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha)]

theorem split_left (s t : Finset α) (f : Finset α → R) :
    (∑ a ∈ (s \ t).powerset, f a) =
      ∑ a ∈ s.powerset, if Disjoint a t then f a else 0 := by
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_powerset,mem_filter,disjoint_left,subset_iff,mem_sdiff]
  grind

theorem split_assoc (s : Finset α) (f : Finset α → Finset α → Finset α → R) :
    (∑ a ∈ s.powerset, ∑ b ∈ (s \ a).powerset, f a b ((s \ a) \ b)) =
      ∑ b ∈ s.powerset, ∑ a ∈ (s \ b).powerset, f a b ((s \ b) \ a) := by
  simp only [split_left]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have h : (s \ a) \ b = (s \ b) \ a := by ext; simp; tauto
  simp only [h,disjoint_comm (a := b)]

def Grass (α R : Type) := Finset α → R

namespace Grass

instance : AddCommGroup (Grass α R) := inferInstanceAs (AddCommGroup (Finset α → R))
instance : One (Grass α R) := ⟨fun s => if s = ∅ then 1 else 0⟩
instance : Mul (Grass α R) :=
  ⟨fun x y s => ∑ a ∈ s.powerset, x a * y (s \ a)⟩

def atSet (x : Grass α R) (s : Finset α) : R := x s

omit [DecidableEq α] [CommRing R] in
@[ext] theorem ext {x y : Grass α R} (h : ∀ s, x.atSet s = y.atSet s) : x = y := funext h

omit [DecidableEq α] in
theorem zero (s : Finset α) : (0 : Grass α R).atSet s = 0 := rfl
omit [DecidableEq α] in
theorem plus (x y : Grass α R) (s : Finset α) : (x+y).atSet s = x.atSet s + y.atSet s := rfl
theorem unit (s : Finset α) : (1 : Grass α R).atSet s = if s = ∅ then 1 else 0 := rfl
theorem product (x y : Grass α R) (s : Finset α) :
    (x*y).atSet s = ∑ a ∈ s.powerset, x.atSet a * y.atSet (s \ a) := rfl

theorem commute (x y : Grass α R) : x*y = y*x := by
  ext s
  rw [product,product,split_comm s (fun a b => x.atSet a * y.atSet b)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem left (x y z : Grass α R) : x*(y*z) = y*(x*z) := by
  ext s
  simp only [product,mul_sum,← mul_assoc]
  rw [split_assoc s (fun a b c => x.atSet a * y.atSet b * z.atSet c)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_comm (x.atSet _)]

theorem one_left (x : Grass α R) : 1*x = x := by
  ext s
  simp [product,unit]

instance : CommRing (Grass α R) where
  mul_comm := commute
  one_mul := one_left
  mul_one x := by rw [commute,one_left]
  mul_assoc x y z := by rw [commute (x*y),left,commute z]
  zero_mul x := by ext; simp [product,zero]
  mul_zero x := by ext; simp [product,zero]
  left_distrib x y z := by ext; simp only [product,plus,mul_add,sum_add_distrib]
  right_distrib x y z := by ext; simp only [product,plus,add_mul,sum_add_distrib]

theorem sum {δ : Type} (t : Finset δ) (f : δ → Grass α R) (s : Finset α) :
    (∑ i ∈ t, f i).atSet s = ∑ i ∈ t, (f i).atSet s := by
  exact map_sum (show Grass α R →+ R from ⟨⟨fun x => x.atSet s,rfl⟩,fun _ _ => rfl⟩) f t

end Grass
end
end PhaseTwo.ManuscriptLate.Minors
