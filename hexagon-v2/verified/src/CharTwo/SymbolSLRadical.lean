import CharTwo.SymbolSLCoordinates

/-!
# No normal unipotent subgroup in characteristic two

The trace of a square is the square of the trace. Multiply a unipotent
matrix by each of its two elementary conjugates. Vanishing of all three
traces forces both off-diagonal entries to vanish. This works for
arbitrary normal subgroups of the full group of field-valued points.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
variable {R L : Type} [CommRing R] [Field L]

def tr (x : Mat R) := x 0 0 + x 1 1

theorem tr_square [CharP R 2] (x : Mat R) : tr (x^2) = tr x ^ 2 := by
  calc
    tr (x^2) = tr x ^ 2 + ((x 0 1 * x 1 0 - x 0 0 * x 1 1) +
        (x 0 1 * x 1 0 - x 0 0 * x 1 1)) := by
      rw [tr,pow_two,mul_apply,mul_apply,tr]
      ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

theorem tr_lower (x : Mat R) :
    tr (x * (lower 1 * x * (lower 1)⁻¹)) = tr (x^2) - x 0 1 ^ 2 := by
  have hi : (lower (1 : R))⁻¹ = lower (-1) := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact Matrix.SpecialLinearGroup.ext _ _ fun i j => by
      fin_cases i <;> fin_cases j <;> simp [lower,matrix]
  rw [hi,pow_two]
  simp only [tr,mul_apply]
  simp [lower,matrix]
  ring

theorem tr_upper (x : Mat R) :
    tr (x * (upper 1 * x * (upper 1)⁻¹)) = tr (x^2) - x 1 0 ^ 2 := by
  have hi : (upper (1 : R))⁻¹ = upper (-1) := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact Matrix.SpecialLinearGroup.ext _ _ fun i j => by
      fin_cases i <;> fin_cases j <;> simp [upper,matrix]
  rw [hi,pow_two]
  simp only [tr,mul_apply]
  simp [upper,matrix]
  ring

variable [CharP L 2]

theorem unipotent_trace {x : Mat L} (n : ℕ) (h : x ^ (2^n : ℕ) = 1) : tr x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,pow_one] at h
    rw [h]
    exact CharTwo.add_self_eq_zero (1 : L)
  | succ n ih =>
    rw [pow_succ',pow_mul] at h
    exact eq_zero_of_pow_eq_zero (tr_square x ▸ ih h : tr x ^ 2 = 0)

theorem trivial_radical (U : Subgroup (Mat L)) (hn : U.Normal)
    (hu : ∀ u ∈ U, ∃ n : ℕ, u ^ (2 ^ n : ℕ) = 1) : U = ⊥ := by
  have hz (x : Mat L) (hx : x ∈ U) : tr x = 0 := by
    obtain ⟨n,h⟩ := hu x hx
    exact unipotent_trace n h
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hb := hz _ (U.mul_mem hx (hn.conj_mem x hx (lower 1)))
  have hc := hz _ (U.mul_mem hx (hn.conj_mem x hx (upper 1)))
  rw [tr_lower,hz _ (U.pow_mem hx 2),zero_sub,neg_eq_zero] at hb
  rw [tr_upper,hz _ (U.pow_mem hx 2),zero_sub,neg_eq_zero] at hc
  have h₁ : x 0 1 = 0 := eq_zero_of_pow_eq_zero hb
  have h₂ : x 1 0 = 0 := eq_zero_of_pow_eq_zero hc
  have he : x 1 1 = x 0 0 := (sub_eq_zero.mp (by rw [CharTwo.sub_eq_add];exact hz x hx)).symm
  have h₀ := determinant x
  rw [h₁,zero_mul,sub_zero,he,←pow_two] at h₀
  have ha : x 0 0 = 1 := by
    have heq : x 0 0 ^ 2 = 1 ^ 2 := by rw [h₀,one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h|h
    · exact h
    rwa [CharTwo.neg_eq] at h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact h₁
  · exact h₂
  · exact he.trans ha

end
end CharTwo.SL2
