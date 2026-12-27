import PhaseTwo.ManuscriptLateMinors

/-! # Proposition 12.1, comparison with ordinary matrix determinants -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
variable {m : ℕ}

theorem erase_image {a : Fin (m+1) → α} (ha : Function.Injective a) (i : Fin (m+1)) :
    (univ.image a).erase (a i) = univ.image (a ∘ i.succAbove) := by
  ext x
  rw [mem_erase]
  constructor
  · rintro ⟨hne,hx⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have hj : j ∈ Set.range i.succAbove := by
      rw [Fin.range_succAbove]
      exact fun e => hne (congrArg a e)
    obtain ⟨k,rfl⟩ := hj
    exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
  intro h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact ⟨ha.ne (Fin.succAbove_ne i j),mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩

theorem determinant [CharP R 2] (Z : Matrix α β R) {a : Fin m → α} {b : Fin m → β}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    minor Z (univ.image a) (univ.image b) = (Z.submatrix a b).det := by
  induction m with
  | zero => simp [minor_empty]
  | succ m ih =>
    have hneg : (-1 : R) = 1 := neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)
    have h : a 0 ∈ univ.image a := mem_image.mpr ⟨0,mem_univ _,rfl⟩
    rw [← insert_erase h,minor_insert _ _ _ (notMem_erase _ _),sum_image hb.injOn,
      Matrix.det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    rw [hneg,one_pow,one_mul,Matrix.submatrix_apply,erase_image ha,erase_image hb,
      ih (ha.comp (Fin.succAbove_right_injective (p := (0 : Fin (m+1)))))
        (hb.comp (Fin.succAbove_right_injective (p := j)))]
    rfl

end
end PhaseTwo.ManuscriptLate.Minors
