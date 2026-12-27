import EveSpinReference

/-! A left inverse on the first r image columns, valid for both parities. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open Finset
variable {K : Type} [Field K] [CharP K 2] {n r : ℕ} {alt : Bool} {s : Finset (Fin n)}

omit [CharP K 2] in
theorem e_coord (i j : Fin n) :
    H K alt j (.inl (Minors.e i)) = if i = j then 1 else 0 := by
  simp [H,E,F,Pi.single_apply,ee,Minors.e_ne_f]

theorem dense_e (j : Fin n) (hj : j ∈ s) :
    (dense K alt s).mulVec (E K alt j) = tail K alt s + H K alt j := by
  have he (i : Fin n) : B (H K alt i) (E K alt j) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst i; rw [ite_eq_left rfl]; exact B_H j false
    rw [ite_eq_right h]
    exact B_H_ne h false
  funext k
  simp [dense_entry,he,hj,ite_mul]

omit [CharP K 2] in
theorem total_e (i : Fin n) (hi : i ∈ s) :
    total K alt s (.inl (Minors.e i)) = 1 := by
  simp [total,Finset.sum_apply,e_coord,hi]

omit [CharP K 2] in
theorem tail_e (i : Fin n) (hi : i ∈ s) : tail K alt s (.inl (Minors.e i)) = 1 := by
  rw [tail,Pi.add_apply,total_e i hi,Pi.smul_apply]
  cases alt <;> simp [rad,Z]

/-- Detect the all-ones correction from the sum of the e-coordinates
and the radical row. In even dimension that row has empty index type. -/
def readSum (s : Finset (Fin n)) : Space n alt K →ₗ[K] K where
  toFun x := (∑ i ∈ s, x (.inl (Minors.e i))) + ∑ t : Tail alt, x (.inr t)
  map_add' x y := by simp only [Pi.add_apply,sum_add_distrib]; abel
  map_smul' c x := by simp only [Pi.smul_apply,smul_add,smul_sum,RingHom.id_apply]

omit [CharP K 2] in
theorem read_H (j : Fin n) (hj : j ∈ s) : readSum s (H K alt j) = 1 := by
  simp [readSum,H_rad,e_coord,hj]

theorem read_tail (he : alt = true → Even s.card) : readSum s (tail K alt s) = 0 := by
  have ha : (∑ i ∈ s, tail K alt s (.inl (Minors.e i))) = (s.card : K) := by
    rw [sum_congr rfl (fun i hi => tail_e (K := K) (alt := alt) i hi),sum_const,
      nsmul_eq_mul,mul_one]
  change _ + (∑ t : Tail alt, tail K alt s (.inr t)) = _
  rw [ha]
  cases alt
  · change _ + (∑ t : Fin 1, tail K false s (.inr t)) = _
    rw [Fin.sum_univ_one,tail,Pi.add_apply,total,Finset.sum_apply,Pi.smul_apply]
    simp [H_rad,rad,Z,CharTwo.add_self_eq_zero]
  change _ + (∑ t : Fin 0, _) = _
  simp [cast_even K (he rfl)]

def leftRows (hr : r ≤ n) : Space n alt K →ₗ[K] (Fin r → K) :=
  LinearMap.pi fun i => LinearMap.proj (.inl (Minors.e (Fin.castLE hr i))) + readSum (initial n r)

theorem dense_lower (K : Type) [Field K] [CharP K 2] (hr : r ≤ n) (hp : alt = true → Even r) :
    r ≤ (dense K alt (initial n r)).rank := by
  let L := LinearMap.toMatrix' (leftRows (K := K) (alt := alt) hr)
  let D := dense K alt (initial n r)
  let c : Fin r → Index n alt := fun j => .inl (Minors.e (Fin.castLE hr j))
  have hm (i : Fin r) : Fin.castLE hr i ∈ initial n r := mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  have h : (L*D).submatrix id c = 1 := by
    ext i j
    have e : (L*D).mulVec (E K alt (Fin.castLE hr j)) i =
        (1 : Matrix (Fin r) (Fin r) K) i j := by
      rw [← Matrix.mulVec_mulVec,show D = _ from rfl,dense_e _ (hm j),
        show L = _ from rfl,LinearMap.toMatrix'_mulVec]
      change (_ + _ : Space n alt K) (.inl (Minors.e (Fin.castLE hr i))) +
          readSum (initial n r) (_ + _) = _
      rw [Pi.add_apply,tail_e _ (hm i),e_coord,map_add,read_tail
        (fun ha => by rw [initial_card hr]; exact hp ha),read_H _ (hm j),zero_add,
        add_right_comm,CharTwo.add_self_eq_zero,zero_add,Matrix.one_apply]
      simp only [Fin.castLE_inj]
    rw [E,Matrix.mulVec_single_one] at e
    exact e
  have hl := ((L*D).rank_submatrix_le id c).trans (Matrix.rank_mul_le_right L D)
  rw [h,Matrix.rank_one,Fintype.card_fin] at hl
  exact hl

omit [CharP K 2] in
theorem rank_eq {X Y : End n alt K} (h : SO.Conjugate X Y) : X.rank = Y.rank := by
  obtain ⟨g,hg,he⟩ := h
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hg.1.2
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det g X hu,he,
    Matrix.rank_mul_eq_left_of_isUnit_det g Y hu]

variable [IsAlgClosed K]

theorem reference_rank (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (hl : 1 ≤ r)
    (hr : r ≤ n) (hp : alt = true → Even r) :
    (SO.reference alt n r K).rank = r := by
  apply le_antisymm (SO.ref_mem _ _ _ _).2.2
  rw [rank_eq (ref_dense K hl hr hp)]
  exact dense_lower K hr hp

theorem printed_rank (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (hl : 1 ≤ r)
    (hr : r ≤ n) (hp : alt = true → Even r) :
    SO.Lie (printed K n r alt) ∧ printed K n r alt ^ 2 = 0 ∧ (printed K n r alt).rank = r := by
  have hc := reference_printed K hl hr hp
  obtain ⟨h₁,h₂,_⟩ := SO.conjugate_mem hc (SO.ref_mem _ _ _ _)
  exact ⟨h₁,h₂,(rank_eq hc).symm.trans (reference_rank K hl hr hp)⟩

#print axioms dense_lower
#print axioms reference_rank
#print axioms printed_rank
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
