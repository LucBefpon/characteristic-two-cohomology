import PhaseTwo.ManuscriptLatePfGenerators
import PhaseTwo.ManuscriptLateStraightening

/-! # Proposition 12.1, separating the homogeneous parts of a Pfaffian vector -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}

def slice (j : ℕ) (X : Grass α R) : Grass α R :=
  fun s => if s.card = j then X.atSet s else 0

omit [DecidableEq α] in
theorem slice_apply (j : ℕ) (X : Grass α R) (s : Finset α) :
    (slice j X).atSet s = if s.card = j then X.atSet s else 0 := rfl

theorem slice_add (j : ℕ) (X Y : Grass α R) : slice j (X+Y) = slice j X + slice j Y := by
  ext s
  simp only [slice_apply,plus]
  split <;> simp

theorem slice_sum {ι : Type} (j : ℕ) (s : Finset ι) (X : ι → Grass α R) :
    slice j (∑ i ∈ s, X i) = ∑ i ∈ s, slice j (X i) := by
  ext a
  simp only [slice_apply,Grass.sum]
  split <;> simp

theorem slice_C (j : ℕ) (x : R) (X : Grass α R) : slice j (C x * X) = C x * slice j X := by
  ext s
  simp only [slice_apply,C_mul]
  split <;> simp

theorem slice_lower (j : ℕ) (i : α) (X : Grass α R) :
    lower i (slice (j+1) X) = slice j (lower i X) := by
  ext s
  by_cases hi : i ∈ s
  · simp [slice_apply,lower_apply,hi]
  simp [slice_apply,lower_apply,hi]

theorem slice_line_zero (p : α → R) (X : Grass α R) : slice 0 (line p*X) = 0 := by
  ext s
  by_cases hs : s = ∅ <;> simp [slice_apply,Grass.zero,hs,laplace]

theorem slice_line (j : ℕ) (p : α → R) (X : Grass α R) :
    slice (j+1) (line p * X) = line p * slice j X := by
  ext s
  rw [slice_apply,laplace,laplace,ite_sum_zero]
  refine sum_congr rfl fun i hi => ?_
  have hs := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  rw [slice_apply,card_erase_of_mem hi]
  split_ifs <;> first | rfl | omega | exact (mul_zero _).symm

theorem product_insert (X Y : Grass α R) (s : Finset α) {i : α} (hi : i ∉ s) :
    (X*Y).atSet (insert i s) = (X * lower i Y + lower i X * Y).atSet s := by
  rw [product,sum_powerset_insert hi,plus,product,product]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) (sum_congr rfl fun t ht => ?_)
  · have ht' : i ∉ t := fun h => hi (mem_powerset.mp ht h)
    rw [lower_apply,ite_eq_right (fun h => hi (mem_sdiff.mp h).1)]
    have he : insert i s \ t = insert i (s \ t) := by ext; simp; grind
    rw [he]
  have ht' : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  have he : insert i s \ insert i t = s \ t := by ext; simp; grind
  rw [lower_apply,ite_eq_right ht',he]

theorem slice_zero (P : Mat n R) : slice 0 (vector P) = 1 := by
  ext s
  rw [slice_apply,Grass.unit]
  by_cases hs : s = ∅ <;> simp [hs,vector_empty]

variable [CharP R 2]

theorem slice_one (h : Alternating P) : slice 1 (vector P) = 0 := by
  ext s
  rw [slice_apply,Grass.zero]
  split
  · rename_i hs
    exact (vector_solves h).odd (by rw [hs]; decide)
  rfl

theorem diff_slice (h : Alternating P) (i : Letter n) (j : ℕ) :
    lower i (slice (j+2) (vector P)) = line (P i) * slice j (vector P) := by
  rw [slice_lower,(vector_solves h) i,slice_line]

end
end PhaseTwo.ManuscriptLate.Pf
