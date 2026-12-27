import CharTwo.BarJacobsonBasic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Clearing denominators by squares

Every element of a fraction field has a representative with a square
denominator. The extension of a derivation sends such a representative
to the derivative of its numerator with the denominator unchanged.
This description also covers sums and arbitrary composites of derivations.
-/

namespace CharTwo.Jacobson

noncomputable section
set_option autoImplicit false

variable (R : Type*) [CommRing R] [IsDomain R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

theorem clear_square (x : F) :
    ∃ a s : R, s ≠ 0 ∧ x * algebraMap R F (s ^ 2) = algebraMap R F a := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
  refine ⟨a * s.val, s.val, nonZeroDivisors.coe_ne_zero s, ?_⟩
  rw [pow_two, map_mul, map_mul, ← mul_assoc, h]

variable {R}

theorem denominator_ne_zero (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {s : R} (hs : s ≠ 0) : algebraMap R F (s ^ 2) ≠ 0 :=
  mt IsFractionRing.to_map_eq_zero_iff.mp (pow_ne_zero 2 hs)

/-- Compatibility on fractions with square denominator. -/
def Scales (d : R →+ R) (δ : F → F) : Prop :=
  ∀ (x : F) (a s : R), x * algebraMap R F (s ^ 2) = algebraMap R F a →
    δ x * algebraMap R F (s ^ 2) = algebraMap R F (d a)

variable {d : R →+ R} {δ ε : F → F}

omit [IsDomain R] [IsFractionRing R F] in
theorem Scales.apply_map (h : Scales d δ) (a : R) :
    δ (algebraMap R F a) = algebraMap R F (d a) := by
  simpa using h (algebraMap R F a) a 1 (by simp)

theorem Scales.unique (h : Scales d δ) (k : Scales d ε) : δ = ε := by
  funext x
  obtain ⟨a, s, hs, hx⟩ := clear_square R x
  exact mul_right_cancel₀ (denominator_ne_zero F hs) ((h x a s hx).trans (k x a s hx).symm)

theorem Scales.additive (h : Scales d δ) (x y : F) : δ (x + y) = δ x + δ y := by
  obtain ⟨a, s, hs, hx⟩ := clear_square R x
  obtain ⟨b, t, ht, hy⟩ := clear_square R y
  have hxy : (x + y) * algebraMap R F ((s * t) ^ 2) =
      algebraMap R F (a * t ^ 2 + b * s ^ 2) := by
    rw [mul_pow, map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
    ring
  apply mul_right_cancel₀ (denominator_ne_zero F (mul_ne_zero hs ht))
  rw [h _ _ _ hxy, map_add, map_add]
  have ha := h (algebraMap R F a) (a * t ^ 2) t (by rw [map_mul])
  have hb := h (algebraMap R F b) (b * s ^ 2) s (by rw [map_mul])
  rw [← ha, ← hb, h.apply_map, h.apply_map, ← h _ _ _ hx, ← h _ _ _ hy,
    mul_pow, map_mul]
  ring

theorem Scales.product (h : Scales d δ) (hd : Leibniz d) (x y : F) :
    δ (x * y) = x * δ y + y * δ x := by
  obtain ⟨a, s, hs, hx⟩ := clear_square R x
  obtain ⟨b, t, ht, hy⟩ := clear_square R y
  have hxy : x * y * algebraMap R F ((s * t) ^ 2) =
      algebraMap R F (a * b) := by
    rw [mul_pow, map_mul, map_mul, ← hx, ← hy]
    ring
  apply mul_right_cancel₀ (denominator_ne_zero F (mul_ne_zero hs ht))
  rw [h _ _ _ hxy, hd, map_add, map_mul, map_mul, ← h _ _ _ hx, ← h _ _ _ hy,
    ← hx, ← hy, mul_pow, map_mul]
  ring

/-- This is the only existence step in extending the operator.  Differentiating
the cross-product identity shows the value is independent of the fraction. -/
theorem scales_exists [CharP R 2] (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (d : R →+ R) (hd : Leibniz d) : ∃ δ : F → F, Scales d δ := by
  choose a s hs hx using fun x : F => clear_square R x
  refine ⟨fun x => algebraMap R F (d (a x)) / algebraMap R F (s x ^ 2), ?_⟩
  intro x b t ht
  have he : a x * t ^ 2 = b * s x ^ 2 := by
    apply IsFractionRing.injective R F
    rw [map_mul, map_mul, ← hx, ← ht]
    ring
  have he' := congrArg d he
  rw [hd, hd, hd.sq, hd.sq, mul_zero, mul_zero, zero_add, zero_add] at he'
  have hne := denominator_ne_zero F (hs x)
  apply mul_right_cancel₀ hne
  rw [mul_right_comm, div_mul_cancel₀ _ hne, mul_comm (algebraMap R F (d (a x))),
    mul_comm (algebraMap R F (d b)), ← map_mul, ← map_mul, he']

end

end CharTwo.Jacobson
