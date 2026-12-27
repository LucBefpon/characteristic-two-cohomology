import RealizationExponential

/-! # Conjugating by the polynomial one-parameter groups -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open Module.End Finset
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
  {X : Module.End L M} {v : M}

theorem nil_br (hx : IsNilpotent X) : IsNilpotent (br X) :=
  (LinearMap.commute_mulLeft_right (R := L) X X).isNilpotent_sub
    ((LinearMap.isNilpotent_mulLeft_iff L _).mpr hx)
    ((LinearMap.isNilpotent_mulRight_iff L _).mpr hx)

theorem exp_apply_eq (hx : IsNilpotent X) (t : L) {n : ℕ} (hn : (X^n) v = 0) :
    expAt t X v = ∑ i ∈ range n, (t^i / (i.factorial : L)) • (X^i) v := by
  obtain ⟨k,hk⟩ := hx
  rw [expAt_eq (pow_eq_zero_of_le (Nat.le_add_left k n) hk),LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  symm
  refine sum_subset (range_mono (Nat.le_add_right _ k)) ?_
  intro j _ hj
  have h : n ≤ j := Nat.le_of_not_gt (mt mem_range.mpr hj)
  rw [← Nat.sub_add_cancel h,pow_add X,mul_apply_eq_comp,hn,map_zero,smul_zero]

theorem series_left (X : Module.End L M) (hx : IsNilpotent X) :
    series L (LinearMap.mulLeft L X) = LinearMap.mulLeft L (series L X) := by
  obtain ⟨k,hk⟩ := hx
  rw [series_eq L (show (LinearMap.mulLeft L X)^k = 0 by
    rw [LinearMap.pow_mulLeft,hk,LinearMap.mulLeft_eq_zero_iff]),series_eq L hk]
  apply LinearMap.ext
  intro Y
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.pow_mulLeft,
    LinearMap.mulLeft_apply,sum_mul,smul_mul_assoc]

theorem series_right (X : Module.End L M) (hx : IsNilpotent X) :
    series L (LinearMap.mulRight L X) = LinearMap.mulRight L (series L X) := by
  obtain ⟨k,hk⟩ := hx
  rw [series_eq L (show (LinearMap.mulRight L X)^k = 0 by
    rw [LinearMap.pow_mulRight,hk,LinearMap.mulRight_eq_zero_iff]),series_eq L hk]
  apply LinearMap.ext
  intro Y
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.pow_mulRight,
    LinearMap.mulRight_apply,mul_sum,mul_smul_comm]

section
variable [CharZero L]

def flow (hx : IsNilpotent X) (t : L) : (Module.End L M)ˣ where
  val := expAt t X
  inv := expAt (-t) X
  val_inv := by rw [← expAt_add hx,add_neg_cancel,expAt_zero]
  inv_val := by rw [← expAt_add hx,neg_add_cancel,expAt_zero]

theorem flow_add (hx : IsNilpotent X) (t u : L) : flow hx (t+u) = flow hx t * flow hx u :=
  Units.ext (expAt_add hx t u)

theorem flow_neg (hx : IsNilpotent X) (t : L) : flow hx (-t) = (flow hx t)⁻¹ := Units.ext rfl

theorem flow_zero (hx : IsNilpotent X) : flow hx (0:L) = 1 := Units.ext expAt_zero

end

def conj (u : (Module.End L M)ˣ) : Module.End L (Module.End L M) :=
  LinearMap.mulLeft L u.val * LinearMap.mulRight L u⁻¹.val

theorem conj_apply (u : (Module.End L M)ˣ) (Y : Module.End L M) :
    conj u Y = u.val * Y * u⁻¹.val := (mul_assoc _ _ _).symm

theorem conj_mul (u w : (Module.End L M)ˣ) (Y : Module.End L M) :
    conj (u*w) Y = conj u (conj w Y) := by
  simp only [conj_apply,mul_inv_rev,Units.val_mul,mul_assoc]

theorem conj_one (Y : Module.End L M) : conj 1 Y = Y := by
  rw [conj_apply,inv_one,Units.val_one,one_mul,mul_one]

variable [CharZero L]

theorem conj_flow (hx : IsNilpotent X) (t : L) : conj (flow hx t) = expAt t (br X) := by
  have he : t • br X = LinearMap.mulLeft L (t • X) + LinearMap.mulRight L (-t • X) := by
    apply LinearMap.ext
    intro Y
    rw [LinearMap.smul_apply,br_eq,smul_sub,LinearMap.add_apply,LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply,smul_mul_assoc,mul_smul_comm,neg_smul,sub_eq_add_neg]
  rw [expAt,he,series_sum L (LinearMap.commute_mulLeft_right (R := L) _ _)
    ((LinearMap.isNilpotent_mulLeft_iff L _).mpr (hx.smul t))
    ((LinearMap.isNilpotent_mulRight_iff L _).mpr (hx.smul (-t))),
    series_left _ (hx.smul t),series_right _ (hx.smul (-t))]
  rfl

theorem conj_quadratic (hx : IsNilpotent X) (t : L) {Y : Module.End L M}
    (hz : br X (br X (br X Y)) = 0) :
    conj (flow hx t) Y = Y + t • br X Y + (t^2/2) • br X (br X Y) := by
  rw [conj_flow,exp_apply_eq (nil_br hx) t (n := 3) (v := Y)
    (by rw [pow_succ',pow_two,mul_apply_eq_comp,mul_apply_eq_comp,hz])]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,one_apply_eq_self,
    Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,
    div_one,one_smul,pow_two,mul_apply_eq_comp]

#print axioms conj_flow
#print axioms conj_quadratic
end PhaseTwo.Manuscript.Forms.Construction
