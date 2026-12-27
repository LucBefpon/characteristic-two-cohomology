import PhaseTwo.ManuscriptLinearScalar
import PhaseTwo.ManuscriptLateGram

/-! # Section 12, complementary minors without dividing by factorials -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


open Minors.Grass

theorem uniform (d : R) (I J : Sets n) :
    minor (d • (1 : Sq n R)) I J = if I = J then d^I.card else 0 := by
  induction I using Finset.induction_on generalizing J with
  | empty => simp [minor_empty,eq_comm]
  | @insert i I hi ih =>
    rw [minor_insert _ _ _ hi]
    by_cases hj : i ∈ J
    · rw [sum_eq_single_of_mem i hj]
      · rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,ih,card_insert_of_notMem hi]
        have he : insert i I = J ↔ I = J.erase i := by
          refine ⟨fun h => ?_,fun h => by rw [h,insert_erase hj]⟩
          rw [← h,erase_insert hi]
        simp only [he,pow_succ',mul_ite,mul_zero]
      intro b _ hb
      rw [Matrix.smul_apply,Matrix.one_apply_ne hb.symm,smul_zero,zero_mul]
    rw [ite_eq_right (show insert i I ≠ J from fun h => hj (h ▸ mem_insert_self _ _))]
    apply sum_eq_zero
    intro b hb
    have hn : i ≠ b := fun h => hj (h.symm ▸ hb)
    rw [Matrix.smul_apply,Matrix.one_apply_ne hn,smul_zero,zero_mul]

variable [CharP R 2]

theorem whole (Y : Sq n R) : minor Y univ univ = Y.det := by
  simpa using determinant Y (Function.injective_id (α := Fin n))
    (Function.injective_id (α := Fin n))

theorem pair_at_top (Y : Sq n R) (J H : Sets n) :
    (rows Y J * rows Y Hᶜ).atSet univ = if J = H then Y.det else 0 := by
  by_cases hd : Disjoint J Hᶜ
  case neg =>
    rw [repeat_rows _ _ hd,Grass.zero]
    rw [ite_eq_right (show J ≠ H from fun he => hd (by rw [he];exact disjoint_left.mpr fun _ h h' => mem_compl.mp h' h))]
  have hj : J ⊆ H := fun i hi => Classical.byContradiction fun h => disjoint_left.mp hd hi (mem_compl.mpr h)
  rw [rows,rows,← prod_union hd]
  change minor Y (J ∪ Hᶜ) univ = _
  by_cases hh : J = H
  · rw [hh,sup_compl_eq_top,ite_eq_left rfl];exact whole Y
  rw [ite_eq_right hh]
  apply minor_wrong
  rw [card_union_of_disjoint hd,card_compl]
  have ht := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hj,hh⟩)
  have hH : H.card ≤ n := by simpa using card_le_univ H
  simp
  omega

theorem identity_minors (Y : Sq n R) (A H : Sets n) :
    Y.det^A.card * minor Y Hᶜ Aᶜ = minor Y.adjugate A H * Y.det := by
  let t := (rows (Y.adjugate * Y) A * rows Y Hᶜ).atSet univ
  have hl : t = Y.det^A.card * minor Y Hᶜ Aᶜ := by
    dsimp only [t]
    rw [Matrix.adjugate_mul,Grass.product,sum_eq_single_of_mem A (mem_powerset.mpr (subset_univ A))]
    · change minor (Y.det • (1 : Sq n R)) A A * minor Y Hᶜ (univ \ A) = _
      rw [uniform,ite_eq_left rfl,compl_eq_univ_sdiff A]
    intro J _ hj
    change minor (Y.det • (1 : Sq n R)) A J * _ = _
    rw [uniform,ite_eq_right hj.symm,zero_mul]
  rw [← hl]
  dsimp only [t]
  rw [rows_product,sum_mul,Grass.sum]
  simp only [mul_assoc,Grass.C_mul,pair_at_top,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem complementary [IsDomain R] {Y : Sq n R} (hy : Y.det ≠ 0) (A H : Sets n)
    (ha : 0 < A.card) :
    minor Y.adjugate A H = Y.det^(A.card-1) * minor Y Hᶜ Aᶜ := by
  apply mul_right_cancel₀ hy
  rw [← identity_minors,mul_right_comm (Y.det^(_-1)),← pow_succ,Nat.sub_add_cancel ha]

end
end PhaseTwo.ManuscriptLate.LinearCone
