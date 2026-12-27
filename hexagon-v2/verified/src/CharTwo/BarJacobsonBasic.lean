import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Restricted spans of derivations

The span is in additive maps, so the scalar field of constants need not be fixed
before forming it.  In characteristic two the commutator is the sum of the two
composites.  The formulas here also hold for this sum in arbitrary characteristic.
-/

namespace CharTwo.Jacobson

noncomputable section
set_option autoImplicit false

variable {R : Type*} [CommRing R] {ι : Type*}

/-- An additive derivation, without any prescribed ground field. -/
def Leibniz (d : R →+ R) : Prop := ∀ x y, d (x * y) = x * d y + y * d x

/-- Derivations with arbitrary coefficients in the ambient ring. -/
def operators (D : ι → R →+ R) : Submodule R (R →+ R) :=
  Submodule.span R (Set.range D)

variable {D : ι → R →+ R} {u v : R →+ R}

theorem generator_mem (D : ι → R →+ R) (i : ι) : D i ∈ operators D :=
  Submodule.subset_span (Set.mem_range_self i)

theorem Leibniz.one (h : Leibniz u) : u 1 = 0 := by
  exact add_eq_left.mp (by simpa only [one_mul] using (h 1 1).symm)

theorem Leibniz.sq [CharP R 2] (h : Leibniz u) (x : R) : u (x ^ 2) = 0 := by
  rw [pow_two, h, CharTwo.add_self_eq_zero]

theorem Leibniz.zero : Leibniz (0 : R →+ R) := by
  intro x y
  simp

theorem Leibniz.add (hu : Leibniz u) (hv : Leibniz v) : Leibniz (u + v) := by
  intro x y
  simp only [AddMonoidHom.add_apply, hu x y, hv x y]
  ring

theorem Leibniz.smul (hu : Leibniz u) (a : R) : Leibniz (a • u) := by
  intro x y
  simp only [AddMonoidHom.smul_apply, smul_eq_mul, hu x y]
  ring

theorem leibniz_of_mem (hD : ∀ i, Leibniz (D i)) (hu : u ∈ operators D) : Leibniz u := by
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hD i
  | zero => exact Leibniz.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

theorem zero_of_mem {a : R} (ha : ∀ i, D i a = 0) (hu : u ∈ operators D) :
    u a = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ha i
  | zero => rfl
  | add x y _ _ hx hy => rw [AddMonoidHom.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [AddMonoidHom.smul_apply, hx, smul_zero]

theorem bracket_mem_right (hD : ∀ i, Leibniz (D i)) (hu : u ∈ operators D)
    (hb : ∀ i, u.comp (D i) + (D i).comp u ∈ operators D) (hv : v ∈ operators D) :
    u.comp v + v.comp u ∈ operators D := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hb i
  | zero => simp
  | add x y _ _ hx hy =>
    convert (operators D).add_mem hx hy using 1
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add]
    ring
  | smul a x hmul hx =>
    convert (operators D).add_mem ((operators D).smul_mem a hx)
      ((operators D).smul_mem (u a) hmul) using 1
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.smul_apply, smul_eq_mul, leibniz_of_mem hD hu a]
    ring

theorem bracket_mem (hD : ∀ i, Leibniz (D i))
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    (hu : u ∈ operators D) (hv : v ∈ operators D) :
    u.comp v + v.comp u ∈ operators D := by
  apply bracket_mem_right hD hu _ hv
  intro i
  rw [add_comm]
  exact bracket_mem_right hD (generator_mem D i) (hcomm i) hu

theorem square_mem (hD : ∀ i, Leibniz (D i))
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D)
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    (hu : u ∈ operators D) : u.comp u ∈ operators D := by
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hsq i
  | zero => simp
  | add x y hxm hym hx hy =>
    convert (operators D).add_mem ((operators D).add_mem hx hy)
      (bracket_mem hD hcomm hxm hym) using 1
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add]
    ring
  | smul a x hmul hx =>
    convert (operators D).add_mem ((operators D).smul_mem (a ^ 2) hx)
      ((operators D).smul_mem (a * x a) hmul) using 1
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.smul_apply, smul_eq_mul, leibniz_of_mem hD hmul a]
    ring

end

end CharTwo.Jacobson
