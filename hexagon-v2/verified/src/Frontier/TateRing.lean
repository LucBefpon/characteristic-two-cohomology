import Frontier.TateStatement

/-! # The Tate ideal and the multiplicative norm -/
namespace Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

variable {A : Type*} [CommRing A]

theorem fixedRing_eq {s : A →+* A} (x : fixedRing s) : s x.val = x.val := x.property

/-- Boundary ideal within the fixed subring. -/
def normIdeal (s : A →+* A) : Ideal (fixedRing s) where
  carrier := {x | ∃ a, a + s a = x.val}
  zero_mem' := ⟨0, by rw [map_zero, add_zero]; rfl⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    change a + b + s (a + b) = x.val + y.val
    rw [map_add, add_add_add_comm, ha, hb]
  smul_mem' := by
    intro r x hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨r.val * a, ?_⟩
    change r.val * a + s (r.val * a) = r.val * x.val
    rw [map_mul, fixedRing_eq r, ← mul_add, ha]

def multiplicative (s : A →+* A) (hs : Function.Involutive s) (a : A) : fixedRing s :=
  ⟨a * s a, by change s (a * s a) = a * s a; rw [map_mul, hs a, mul_comm]⟩

/-- The mixed term in the failure of additivity is itself an additive norm. -/
def normMap (s : A →+* A) (hs : Function.Involutive s) :
    A →+* (↥(fixedRing s) ⧸ normIdeal s) where
  toFun a := Ideal.Quotient.mk (normIdeal s) (multiplicative s hs a)
  map_one' := by
    have h : multiplicative s hs 1 = 1 := by
      apply Subtype.ext
      change 1 * s 1 = (1 : A)
      rw [map_one, one_mul]
    rw [h, map_one]
  map_zero' := by
    have h : multiplicative s hs 0 = 0 := by
      apply Subtype.ext
      change 0 * s 0 = (0 : A)
      rw [zero_mul]
    rw [h, map_zero]
  map_mul' := by
    intro a b
    rw [← map_mul]
    apply congrArg (Ideal.Quotient.mk (normIdeal s))
    apply Subtype.ext
    change a * b * s (a * b) = a * s a * (b * s b)
    rw [map_mul, mul_mul_mul_comm]
  map_add' := by
    intro a b
    rw [← map_add, Ideal.Quotient.eq]
    refine ⟨a * s b, ?_⟩
    change a * s b + s (a * s b) = (a + b) * s (a + b) - (a * s a + b * s b)
    apply eq_sub_iff_add_eq.mpr
    rw [map_mul, hs b, mul_comm (s a) b, map_add, add_mul, mul_add, mul_add,
      add_add_add_comm, add_comm (a * s b) (a * s a)]

theorem norm_fixed_square (s : A →+* A) (hs : Function.Involutive s) (y : fixedRing s) :
    normMap s hs y.val = (Ideal.Quotient.mk (normIdeal s) y)^2 := by
  have h : multiplicative s hs y.val = y * y := by
    apply Subtype.ext
    change y.val * s y.val = y.val * y.val
    rw [fixedRing_eq y]
  change Ideal.Quotient.mk (normIdeal s) (multiplicative s hs y.val) = _
  rw [h, map_mul, pow_two]

theorem rings : ringStatement := by
  intro A _ _ s hs
  refine ⟨normIdeal s, normMap s hs, fun _ => Iff.rfl,
    fun a => ⟨multiplicative s hs a, rfl, rfl⟩, norm_fixed_square s hs, ?_⟩
  intro B C _ _ r ev surj agree detect
  let r₀ := r.comp (fixedRing s).subtype
  have kill : ∀ y ∈ normIdeal s, r₀ y = 0 := by
    intro y hy
    obtain ⟨a, ha⟩ := hy
    change r y.val = 0
    rw [← ha, map_add, agree, ← map_add, CharTwo.add_self_eq_zero, map_zero]
  let F := Ideal.Quotient.lift (normIdeal s) r₀ kill
  have rep : ∀ y, F (Ideal.Quotient.mk (normIdeal s) y) = r y.val := fun _ => rfl
  have inj : Function.Injective (ev.comp F) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (detect y h)
  have sq : ∀ a, F (normMap s hs a) = (r a)^2 := by
    intro a
    change r (a * s a) = _
    rw [map_mul, agree, pow_two]
  have all : ∀ b : B, ∃ x, F x = b^2 := by
    intro b
    obtain ⟨a, rfl⟩ := surj b
    exact ⟨normMap s hs a, sq a⟩
  refine ⟨F, rep, inj, ?_, sq, all, ?_⟩
  · intro x y hxy
    exact inj (congrArg ev hxy)
  · intro hred
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    obtain ⟨x, hx⟩ := all b
    have hz : (ev.comp F) x = 0 := by
      change ev (F x) = 0
      rw [hx, map_pow, hb, pow_two, zero_mul]
    have zx := (injective_iff_map_eq_zero _).mp inj x hz
    have nilp : IsNilpotent b := ⟨2, hx.symm.trans (by rw [zx, map_zero])⟩
    exact nilp.eq_zero

end
end Frontier.Tate
