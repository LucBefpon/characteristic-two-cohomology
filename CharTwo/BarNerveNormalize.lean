import CharTwo.BarNerveHomotopy

/-!
# Normalization of the inhomogeneous bar complex
Restriction followed by extension is homotopic to the identity,
compatibly with the cohomological degree.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open Cochain
open Resolution (V reduced)
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

variable [CharP K 2]

theorem hom_rho (x : V ε) (f : Cochain K A) :
    hom ε (rho ε x f) = rho ε x (hom ε f) := by
  ext l
  cases l with
  | nil => simp
  | cons y l =>
    rw [← shift_apply, shift_hom, shift_one_rho, shift_zero_cochain, smul_zero,
      add_zero, shift_rho, reduced_val, ← shift_apply y, shift_rho, shift_ideal_hom]

/-- The sum of the normalization projection and the two homotopy terms. -/
def corrected (f : Cochain K A) : Cochain K A :=
  inc ε (res ε f) + (delta ε (hom ε f) + hom ε (delta ε f))

theorem shift_ideal_corrected (x : V ε) (f : Cochain K A) :
    shift x.val (corrected ε f) = corrected ε (shift x.val f) := by
  simp only [corrected, shift_sum, shift_inc, reduced_val, shift_res, shift_ideal_delta,
    shift_ideal_hom, map_add, hom_rho]
  rw [add_add_add_comm (delta ε _) _ (hom ε _), Resolution.add_self (K := K), add_zero]

theorem shift_one_corrected (f : Cochain K A) : shift 1 (corrected ε f) = shift 1 f := by
  rw [corrected, shift_sum, shift_one_inc, zero_add, shift_sum, shift_one_delta,
    shift_one_hom, shift_one_hom, shift_one_delta, shift_sum, shift_one_delta,
    shift_edge_mul, map_one, one_smul, ← add_assoc, Resolution.add_self (K := K), zero_add]

theorem corrected_eq (f : Cochain K A) : corrected ε f = f := by
  ext l
  induction l generalizing f with
  | nil => simp [corrected]
  | cons x l ih =>
    rw [← shift_apply x (corrected ε f), split_shift ε, shift_one_corrected,
      shift_ideal_corrected, ← shift_apply x f, split_shift ε x f, Cochain.add_apply,
      Cochain.add_apply, ih]

/-- The normalization homotopy, in every degree including degree zero. -/
theorem normalization (f : Cochain K A) :
    f - inc ε (res ε f) = delta ε (hom ε f) + hom ε (delta ε f) :=
  sub_eq_iff_eq_add'.mpr (corrected_eq ε f).symm

theorem normalization_cycle {f : Cochain K A} (hf : delta ε f = 0) :
    f - inc ε (res ε f) = delta ε (hom ε f) := by
  rw [normalization, hf, map_zero, add_zero]

theorem normalized_boundary {f : Cochain K A} (h : Normalized f) :
    (∃ g, delta ε g = f) ↔ ∃ z, d K (V ε) z = res ε f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨res ε g, (res_delta ε g).symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨inc ε z, by rw [← inc_d, hz, (inc_res_iff ε f).mpr h]⟩


end
end CharTwo.Bar.Nerve
