import PhaseTwo.ManuscriptLateExteriorLine

/-! # Proposition 12.1, the two Laplace expansions in characteristic two -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass

def rows (Z : Matrix α β R) (I : Finset α) : Grass β R := ∏ i ∈ I, line (Z i)

def minor (Z : Matrix α β R) (I : Finset α) (H : Finset β) : R := (rows Z I).atSet H

variable (Z : Matrix α β R) (I : Finset α) (H : Finset β)

omit [DecidableEq α] in
theorem rows_empty : rows Z ∅ = 1 := prod_empty

theorem rows_insert {i : α} (hi : i ∉ I) :
    rows Z (insert i I) = line (Z i) * rows Z I := prod_insert hi

omit [DecidableEq α] in
theorem minor_empty : minor Z ∅ H = if H = ∅ then 1 else 0 := by
  rw [minor,rows_empty,Grass.unit]

theorem minor_insert {i : α} (hi : i ∉ I) :
    minor Z (insert i I) H = ∑ j ∈ H, Z i j * minor Z I (H.erase j) := by
  unfold minor
  rw [rows_insert _ _ hi,laplace]

theorem minor_singleton (i : α) (j : β) :
    minor Z {i} {j} = Z i j := by
  rw [← insert_empty_eq,minor_insert _ _ _ (notMem_empty _),sum_singleton,erase_singleton,
    minor_empty,ite_eq_left rfl,mul_one]

theorem minor_wrong (h : I.card ≠ H.card) : minor Z I H = 0 := by
  induction I using Finset.induction_on generalizing H with
  | empty => rw [minor_empty,ite_eq_right (show H ≠ ∅ from fun he => h (by rw [he]; rfl))]
  | @insert i I hi ih =>
    rw [minor_insert _ _ _ hi]
    apply sum_eq_zero
    intro j hj
    rw [ih _ (by rw [card_erase_of_mem hj]; rw [card_insert_of_notMem hi] at h
                 have := card_pos.mpr ⟨j,hj⟩; omega),mul_zero]

theorem minor_map (φ : R →+* S) : φ (minor Z I H) = minor (Z.map φ) I H := by
  induction I using Finset.induction_on generalizing H with
  | empty => simp [minor_empty,apply_ite φ]
  | @insert i I hi ih =>
    rw [minor_insert _ _ _ hi,minor_insert _ _ _ hi,map_sum]
    exact sum_congr rfl fun _ _ => by rw [map_mul,ih,Matrix.map_apply]

variable [CharP R 2]

theorem lower_rows (j : β) : lower j (rows Z I) =
    ∑ i ∈ I, C (Z i j) * rows Z (I.erase i) := by
  induction I using Finset.induction_on with
  | empty => rw [rows_empty,lower_one,sum_empty]
  | @insert i I hi ih =>
    rw [rows_insert _ _ hi,lower_line,ih,mul_sum,sum_insert hi,erase_insert hi]
    congr 1
    apply sum_congr rfl
    intro a ha
    have hia : i ≠ a := fun e => hi (e ▸ ha)
    rw [erase_insert_of_ne hia,rows_insert _ _ (fun h => hi (mem_of_mem_erase h)),mul_left_comm]

theorem minor_append {j : β} (hj : j ∉ H) :
    minor Z I (insert j H) = ∑ i ∈ I, Z i j * minor Z (I.erase i) H := by
  have h := congrArg (fun x : Grass β R => x.atSet H) (lower_rows Z I j)
  simp only [lower_apply,ite_eq_right hj,Grass.sum,C_mul] at h
  exact h

theorem transpose : minor Z I H = minor Z.transpose H I := by
  induction I using Finset.induction_on generalizing H with
  | empty =>
    by_cases he : H = ∅
    · subst H; simp [minor_empty]
    rw [minor_empty,ite_eq_right he,minor_wrong _ _ _ (by simp [he])]
  | @insert i I hi ih =>
    rw [minor_insert _ _ _ hi,minor_append _ _ _ hi]
    exact sum_congr rfl fun j _ => by rw [ih,Matrix.transpose_apply]

theorem repeat_rows {J : Finset α} (h : ¬ Disjoint I J) : rows Z I * rows Z J = 0 := by
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
  have h' (A : Finset α) (ha : i ∈ A) : rows Z A = line (Z i) * rows Z (A.erase i) :=
    (mul_prod_erase _ _ ha).symm
  rw [h' I hi,h' J hj,mul_mul_mul_comm,line_square,zero_mul]

end
end PhaseTwo.ManuscriptLate.Minors
