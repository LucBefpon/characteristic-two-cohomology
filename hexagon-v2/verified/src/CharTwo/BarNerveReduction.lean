import CharTwo.BarNerveDifferential

/-! Compatibility of the differential with augmentation splitting. -/
namespace CharTwo.Bar.Nerve
noncomputable section
open Cochain
open Resolution (V reduced)
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)


/-- The first face remaining when the first variable has augmentation zero. -/
def rho (x : V ε) (f : Cochain K A) : Cochain K A :=
  shift x.val (delta ε f) - delta ε (shift x.val f)

theorem shift_ideal_delta (x : V ε) (f : Cochain K A) :
    shift x.val (delta ε f) = delta ε (shift x.val f) + rho ε x f := by
  unfold rho
  rw [add_sub_cancel]

@[simp] theorem rho_nil [CharP K 2] (x : V ε) (f : Cochain K A) : rho ε x f [] = 0 := by
  simp [rho]

theorem shift_rho (x : V ε) (f : Cochain K A) (y : A) :
    shift y (rho ε x f) = shift (x * reduced ε y).val f := by
  have e : (x * reduced ε y).val = x.val * y - ε y • x.val := by
    change x.val * (y - algebraMap K A (ε y)) = _
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def]
  ext l
  simp only [rho, shift_apply, Cochain.sub_apply, delta_apply, Cochain.add_apply, d_cons f,
    edge_mul_cons, show ε x.val = 0 from x.prop, zero_mul, add_zero, mul_cons f, edge_long,
    mul_zero, zero_add, Raw.prepend_cons, e]
  change _ = slot f [] l (x.val * y - ε y • x.val)
  rw [map_sub, map_smul, slot_apply, slot_apply, List.nil_append, List.nil_append, smul_eq_mul]
  ring

@[simp] theorem shift_one_rho (x : V ε) (f : Cochain K A) :
    shift 1 (rho ε x f) = 0 := by
  rw [shift_rho, reduced_one, mul_zero]
  exact shift_zero_arg f

variable [CharP K 2]

theorem shift_delta (x : A) (f : Cochain K A) :
    shift x (delta ε f) = delta ε (shift x f) + rho ε (reduced ε x) f +
      ε x • (edge ε * shift 1 f) := by
  rw [split_shift ε x (delta ε f), shift_ideal_delta, shift_one_delta, split_shift ε x f,
    map_add, map_smul, smul_add, ← add_assoc, add_right_comm (delta ε _)]

theorem inc_d (f : Cochain K (V ε)) :
    inc ε (d K (V ε) f) = delta ε (inc ε f) := by
  ext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    have h : rho ε (reduced ε x) (inc ε f) l =
        Raw.prepend (reduced ε x) f.val (l.map (reduced ε)) := by
      cases l with
      | nil => exact rho_nil _ _ _
      | cons y l =>
        rw [← shift_apply, shift_rho, shift_inc, reduced_val]
        rfl
    rw [inc_apply, List.map_cons, d_cons, ← shift_apply x, shift_delta, shift_one_inc,
      mul_zero, smul_zero, add_zero, shift_inc, Cochain.add_apply, h, ← ih]
    rfl

theorem normalized_delta {f : Cochain K A} (h : Normalized f) :
    Normalized (delta ε f) := by
  rw [← inc_res_iff ε, res_delta, inc_d, (inc_res_iff ε f).mpr h]


end
end CharTwo.Bar.Nerve
