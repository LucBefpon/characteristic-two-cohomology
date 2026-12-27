import Frontier.ReesStatement

namespace Frontier.Rees
set_option autoImplicit false

namespace Family

variable {S A : Type*} [CommRing S] [CommRing A]
  {t : S} {π : S →+* A} {D : S →+ S} {d : A →+ A}
  (h : Family t π D d)
include h

theorem lift (a : A) (ha : d a = 0) : ∃ z, D z = 0 ∧ π z = a := by
  obtain ⟨z, b, hz, hb⟩ := h.symbols a ha
  obtain ⟨c, rfl⟩ := h.onto b
  refine ⟨z + D c, ?_, ?_⟩
  · rw [map_add, hz, h.complex, add_zero]
  · rw [map_add, ← h.reduction, ← hb]

theorem cancel_zero {x : S} (hx : t * x = 0) : x = 0 := by
  exact h.regular (hx.trans (mul_zero t).symm)

theorem power_zero (n : ℕ) {x : S} (hx : t^n * x = 0) : x = 0 := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hx
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hx
    exact ih (h.cancel_zero hx)

theorem linear_pow (n : ℕ) (b : S) : D (t^n * b) = t^n * D b := by
  induction n with
  | zero => simp only [pow_zero, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, h.linear, ih, mul_assoc]

theorem divide (a b : S) (hb : D b = t * a) : ∃ c, D c = a := by
  have hk : d (π b) = 0 := by
    rw [h.reduction]
    exact (h.fiber _).mpr ⟨a, hb⟩
  obtain ⟨z, hz, rz⟩ := h.lift _ hk
  obtain ⟨c, hc⟩ := (h.fiber (b - z)).mp (by rw [map_sub, rz, sub_self])
  refine ⟨c, h.regular ?_⟩
  have e := congrArg D hc
  rw [map_sub, hz, sub_zero, hb, h.linear] at e
  exact e.symm

theorem saturation (n : ℕ) (a : S) :
    (∃ b, D b = t^n * a) ↔ ∃ c, D c = a := by
  constructor
  · induction n with
    | zero => simp only [pow_zero, one_mul, imp_self]
    | succ n ih =>
      rintro ⟨b, hb⟩
      rw [pow_succ', mul_assoc] at hb
      exact ih (h.divide _ b hb)
  · rintro ⟨c, hc⟩
    exact ⟨t^n * c, by rw [h.linear_pow, hc]⟩

theorem cycles (n : ℕ) (b : S) :
    (∃ a, D b = t^n * a) ↔ ∃ z u, D z = 0 ∧ b = z + t^n * u := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨u, hu⟩ := (h.saturation n a).mp ⟨b, ha⟩
    refine ⟨b - t^n * u, u, ?_, (sub_add_cancel b _).symm⟩
    rw [map_sub, h.linear_pow, hu, ha, sub_self]
  · rintro ⟨z, u, hz, rfl⟩
    exact ⟨D u, by rw [map_add, hz, zero_add, h.linear_pow]⟩

theorem reduction_kernel (n : ℕ) (x : S) (hx : D x = 0) :
    (∃ a b, x = D b + t^n * a) ↔ ∃ a b, D a = 0 ∧ x = D b + t^n * a := by
  constructor
  · rintro ⟨a, b, rfl⟩
    rw [map_add, h.complex, zero_add, h.linear_pow] at hx
    exact ⟨a, b, h.power_zero n hx, rfl⟩
  · rintro ⟨a, b, _, e⟩
    exact ⟨a, b, e⟩

theorem fiber_kernel (x : S) (hx : D x = 0) :
    (∃ b, π x = d b) ↔ ∃ a u, D u = 0 ∧ x = D a + t * u := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := h.onto b
    obtain ⟨u, hu⟩ := (h.fiber (x - D a)).mp (by
      rw [map_sub, ← h.reduction, hb, sub_self])
    have e : x = D a + t * u := (sub_eq_iff_eq_add'.mp hu)
    refine ⟨a, u, h.cancel_zero ?_, e⟩
    rw [e, map_add, h.complex, zero_add, h.linear] at hx
    exact hx
  · rintro ⟨a, u, _, rfl⟩
    have hu : π (t * u) = 0 := (h.fiber _).mpr ⟨u, rfl⟩
    exact ⟨π a, by rw [map_add, hu, add_zero, h.reduction]⟩

end Family

theorem specialization : familyStatement := by
  intro S A _ _ t π D d h
  exact ⟨h.lift, h.saturation, h.cycles, h.reduction_kernel, h.fiber_kernel⟩

end Frontier.Rees

