import EveSpinReduction

/-! Identify the dense operator with the reference orbit, using the released
frame and the correction of its last row. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open Finset CharTwo.ExtensionA204.ConcreteExamples
open scoped Matrix
variable {n r : ℕ} {alt : Bool} {K : Type} [Field K] [CharP K 2]

def frame (n : ℕ) (K : Type) [Field K] := SO.baseFrame (1 : Fin n → K)

omit [CharP K 2] in
theorem frame_entry (a : Minors.Letter n) (i : Fin n) :
    frame n K a i = H K alt i (.inl a) := by
  simp [frame,SO.baseFrame,SO.E_entry,SO.F_entry,H,E,F,Pi.single_apply]

omit [CharP K 2] in
theorem H_rad (t : Tail alt) (i : Fin n) : H K alt i (.inr t) = 0 := by
  simp [H,E,F]

omit [CharP K 2] in
theorem test_coord (x : Space n alt K) (i : Fin n) :
    (frame n K).transpose.mulVec ((sympJ K n).mulVec (x ∘ Sum.inl)) i =
      B (H K alt i) x := by
  simp only [B,SO.polar,Matrix.mulVec,dotProduct,Matrix.transpose_apply,frame_entry (alt := alt),
    Function.comp_apply]

omit [CharP K 2] in
theorem restrict_sum (x : Fin n → K) (r : ℕ) :
    (Sp.units r ⬝ᵥ x) = ∑ i ∈ initial n r, x i := by
  simp [initial,dotProduct,Sp.units,ite_mul,Finset.sum_filter]

theorem mask_action (x : Fin n → K) (r : ℕ) (i : Fin n) :
    (SO.mask n r K).mulVec x i =
      if i.val < r then x i + ∑ j ∈ initial n r, x j else 0 := by
  have h (j : Fin n) : SO.mask n r K i j =
      if i.val < r then (if j = i then 1 else 0) + Sp.units r j else 0 := by
    rw [SO.mask_apply,Sp.units]
    by_cases e : j = i
    · subst j
      by_cases hi : i.val < r <;> simp [hi,CharTwo.add_self_eq_zero]
    by_cases hi : i.val < r <;> simp [hi,e,Ne.symm e]
  rw [← restrict_sum]
  by_cases hi : i.val < r <;>
    simp [Matrix.mulVec,dotProduct,h,hi,add_mul,ite_mul,sum_add_distrib]

theorem mask_one (hr : r ≤ n) :
    (SO.mask n r K).mulVec 1 = (1+(r:K)) • Sp.units r := by
  funext i
  rw [mask_action,Pi.smul_apply,Sp.units,smul_eq_mul]
  split <;> simp [initial_card hr]

omit [CharP K 2] in
theorem dense_entry (s : Finset (Fin n)) (x : Space n alt K) (a : Index n alt) :
    (dense K alt s).mulVec x a =
      (∑ i ∈ s, B (H K alt i) x) * tail K alt s a +
        ∑ i ∈ s, B (H K alt i) x * H K alt i a := by
  have h (s : Finset (Fin n)) :
      (∑ i ∈ s, atom (H K alt i) (H K alt i)).mulVec x a =
      ∑ i ∈ s, B (H K alt i) x * H K alt i a := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty,Matrix.zero_mulVec,Pi.zero_apply]
    | insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,Matrix.add_mulVec,Pi.add_apply,ih,atom_apply,
        Pi.smul_apply,smul_eq_mul,B_comm]
  rw [dense,Matrix.add_mulVec,Pi.add_apply,h,atom_apply,Pi.smul_apply,smul_eq_mul,B_comm,B_total]

theorem dense_operator (hr : r ≤ n) :
    dense K alt (initial n r) = SO.operator alt (SO.tensor (frame n K) (SO.mask n r K))
      ((frame n K).mulVec ((r:K) • Sp.units r)) := by
  apply Matrix.mulVec_injective
  funext x a
  let y := (sympJ K n).mulVec (x ∘ Sum.inl)
  rw [dense_entry,tail,Pi.add_apply,Pi.smul_apply,smul_eq_mul,initial_card hr]
  cases a with
  | inl a =>
    have h := congrFun (SO.operator_left (SO.tensor (frame n K) (SO.mask n r K))
      ((frame n K).mulVec ((r:K) • Sp.units r)) x) a
    rw [Function.comp_apply,SO.tensor,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at h
    have hz : rad K n alt (.inl a) = 0 := by cases alt <;> simp [rad,Z]
    rw [SO.tensor,h,hz,mul_zero,add_zero,total,Finset.sum_apply]
    change _ = ∑ i, frame n K a i * ((SO.mask n r K).mulVec ((frame n K).transpose.mulVec y) i)
    simp only [mask_action,frame_entry (alt := alt),mul_ite,mul_zero,← sum_filter,
      show ∀ i, (frame n K).transpose.mulVec y i = B (H K alt i) x from test_coord x,
      mul_add,sum_add_distrib,← Finset.sum_mul]
    rw [add_comm,mul_comm _ (∑ i ∈ initial n r, _)]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  | inr t =>
    have hz : rad K n alt (.inr t) = 1 := by
      cases alt
      · rw [rad,Z,show t = ⟨0,by decide⟩ from Subsingleton.elim (α := Fin 1) _ _,Pi.single_eq_same]
      exact Fin.elim0 t
    rw [SO.operator_right,total,Finset.sum_apply,hz,mul_one,Matrix.mulVec_smul,
      smul_dotProduct,dotProduct_comm,Matrix.dotProduct_mulVec _ (frame n K),← Matrix.mulVec_transpose]
    simp only [H_rad,sum_const_zero,zero_add,mul_zero,add_zero,smul_eq_mul]
    rw [dotProduct_comm,restrict_sum]
    simp only [test_coord]
    exact mul_comm _ _

#print axioms mask_action
#print axioms dense_operator
theorem ref_dense_odd (K : Type) [Field K] [CharP K 2] (hr : r ≤ n) :
    SO.Conjugate (SO.reference false n r K) (dense K false (initial n r)) := by
  let Y := frame n K
  let s := SO.anis false n K
  have hs : s = 0 := SO.anis_false rfl
  have he : IsUnit ((SO.E n K).transpose * Y).det := by
    rw [show (SO.E n K).transpose * Y = 1 from SO.base_top _,Matrix.det_one]
    exact isUnit_one
  obtain ⟨g,hg,hY⟩ := SO.frame_map (alt := false) (s := s) (w := 1)
    (SO.base_iso (1 : Fin n → K)) he (fun i => by simp [SO.base_quad,hs]) (by simp)
  change g.val * SO.baseFrame s = Y at hY
  have hv : SO.flagVec false n r K + (SO.mask n r K).mulVec 1 =
      (r:K) • Sp.units r := by
    rw [mask_one hr,add_smul,one_smul,show SO.flagVec false n r K = Sp.units r from rfl,
      ← add_assoc,twice K,zero_add]
  have ht : g.val * SO.tensor (SO.baseFrame s) (SO.mask n r K) * g.val.transpose =
      SO.tensor Y (SO.mask n r K) := by
    unfold SO.tensor
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (_ * _) _ g.val.transpose,
      ← Matrix.transpose_mul,hY]
  have hw : g.val.mulVec ((SO.baseFrame s).mulVec (SO.flagVec false n r K) +
      (SO.tensor (SO.baseFrame s) (SO.mask n r K)).mulVec ((SO.E n K).mulVec 1)) =
      Y.mulVec ((r:K) • Sp.units r) := by
    rw [SO.tensor,← Matrix.mulVec_mulVec,SO.base_dual,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_add,Matrix.mulVec_mulVec,hY,hv]
  refine ⟨_,hg,?_⟩
  rw [dense_operator hr,SO.reference,SO.transform _ _ (SO.tensor_alt _ (SO.mask_alt _ _ _)),
    ht,hw]

theorem ref_dense_even (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (hl : 1 ≤ r)
    (hr : r ≤ n) (hp : Even r) :
    SO.Conjugate (SO.reference true n r K) (dense K true (initial n r)) := by
  let Y := frame n K
  let i : Fin n := ⟨0,by omega⟩
  have hs : SO.anis true n K = Pi.single i 1 := by
    ext j
    simp [SO.anis,Pi.single_apply,i,Fin.ext_iff]
  have hd : IsUnit ((SO.E n K).transpose * Y).det := by
    rw [show (SO.E n K).transpose * Y = 1 from SO.base_top _,Matrix.det_one]
    exact isUnit_one
  have hq : SO.quad (Y.mulVec (SO.flagVec true n r K +
      (SO.mask n r K).mulVec (SO.anis true n K))) ≠ 0 := by
    unfold Y frame
    rw [SO.q_combination (SO.base_iso (1 : Fin n → K)) (SO.base_quad _),
      SO.flag_true rfl,zero_add,SO.pair_symm (SO.small_symm (SO.mask_alt _ _ _)),
      mask_one hr,cast_even K hp,add_zero,one_smul,hs,dotProduct_single,mul_one,
      Sp.units,ite_eq_left (show i.val < r from hl),one_pow]
    exact one_ne_zero
  rw [dense_operator hr,cast_even K hp,zero_smul]
  have h := SO.open_orbit (SO.mask_alt n r K) (SO.anis_false (alt := true))
    (SO.flag_true (alt := true) (n := n) (r := r) (K := K))
    (SO.base_iso (1 : Fin n → K)) hd hq
  rw [SO.flag_true rfl] at h
  rw [SO.reference,SO.flag_true rfl]
  exact h

theorem ref_dense (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (hl : 1 ≤ r) (hr : r ≤ n) (hp : alt = true → Even r) :
    SO.Conjugate (SO.reference alt n r K) (dense K alt (initial n r)) := by
  cases alt
  · exact ref_dense_odd K hr
  exact ref_dense_even K hl hr (hp rfl)

theorem conjugate_via {X Y D : End n alt K} (hx : SO.Conjugate X D) (hy : SO.Conjugate Y D) :
    SO.Conjugate X Y := by
  obtain ⟨g,hg,he⟩ := hx
  obtain ⟨h,hh,hh'⟩ := hy
  obtain ⟨z,rfl⟩ := (field_range h).mpr hh
  have inv : SO.Special (toMatrix z⁻¹) := (field_range _).mp ⟨_,rfl⟩
  refine ⟨_,special_mul inv hg,?_⟩
  apply (hh.1.2).mul_left_cancel
  have hc : toMatrix z * toMatrix z⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [← mul_assoc,← mul_assoc,hc,one_mul,he,← mul_assoc,hh',mul_assoc D,
    ← mul_assoc (toMatrix z),hc,one_mul]

theorem reference_blocks (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (hl : 1 ≤ r) (hr : r ≤ n) (hp : alt = true → Even r) (o : Bool) :
    SO.Conjugate (SO.reference alt n r K) (blocks K alt o (indices n r)) :=
  conjugate_via (ref_dense K hl hr hp) (reduce_printed K hr hp o)

theorem reference_printed (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (hl : 1 ≤ r) (hr : r ≤ n) (hp : alt = true → Even r) :
    SO.Conjugate (SO.reference alt n r K) (printed K n r alt) :=
  reference_blocks K hl hr hp false

#print axioms ref_dense_odd
#print axioms ref_dense_even
#print axioms reference_blocks
#print axioms reference_printed
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
