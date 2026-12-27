import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import CharTwo.SymbolWeights
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! # Character and cocharacter coordinates for split tori -/
namespace CharTwo
noncomputable section
set_option autoImplicit false

abbrev Lattice (r : ℕ) := Fin r → ℤ
abbrev TorusPoints (K : Type) [Field K] (r : ℕ) := Fin r → Kˣ

namespace Lattice
variable {r : ℕ} {K : Type} [Field K]

def pair (a b : Lattice r) : ℤ := ∑ i, a i * b i

@[simp] theorem zero_pair (b : Lattice r) : pair 0 b = 0 := by simp [pair]
@[simp] theorem pair_zero (a : Lattice r) : pair a 0 = 0 := by simp [pair]

theorem add_pair (a b c : Lattice r) : pair (a+b) c = pair a c + pair b c := by
  simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem pair_add (a b c : Lattice r) : pair a (b+c) = pair a b + pair a c := by
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The Laurent monomial attached to a weight. -/
def character (a : Lattice r) (t : TorusPoints K r) : Kˣ := ∏ i, t i ^ a i

/-- Evaluation of the cocharacter in the chosen coordinates. -/
def cocharacter (b : Lattice r) (s : Kˣ) : TorusPoints K r := fun i => s ^ b i

theorem character_pair (a b : Lattice r) (s : Kˣ) :
    character a (cocharacter b s) = s ^ pair a b := by
  simp only [character, cocharacter, pair, ← zpow_mul, mul_comm (b _)]
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

@[simp] theorem character_zero (t : TorusPoints K r) : character 0 t = 1 := by
  simp [character]

@[simp] theorem character_one (a : Lattice r) : character a (1 : TorusPoints K r) = 1 := by
  simp [character]

theorem character_add (a b : Lattice r) (t : TorusPoints K r) :
    character (a+b) t = character a t * character b t := by
  simp only [character, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem character_mul (a : Lattice r) (x y : TorusPoints K r) :
    character a (x*y) = character a x * character a y := by
  simp only [character, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

theorem character_neg (a : Lattice r) (t : TorusPoints K r) :
    character (-a) t = (character a t)⁻¹ := by simp [character, zpow_neg]

theorem character_inv (a : Lattice r) (t : TorusPoints K r) :
    character a t⁻¹ = (character a t)⁻¹ := by simp [character]

theorem character_coord (a : Lattice r) (i : Fin r) (z : Kˣ) :
    character a (fun j => if i = j then z else 1) = z ^ a i := by
  unfold character
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

open Polynomial in
theorem powers_separate [Infinite K] {n : ℤ} (h : ∀ z : Kˣ, z ^ n = 1) : n = 0 := by
  have hh (z : Kˣ) : z ^ n.natAbs = 1 := by
    rw [← zpow_natCast, Int.natCast_natAbs]
    rcases le_total 0 n with hn | hn
    · rw [abs_of_nonneg hn, h]
    · rw [abs_of_nonpos hn, zpow_neg, h, inv_one]
  have he : (X : K[X]) ^ (n.natAbs + 1) = X := by
    apply Polynomial.funext
    intro x
    rw [eval_pow, eval_X, pow_succ]
    by_cases hx : x = 0
    · rw [hx, mul_zero]
    have hz : x ^ n.natAbs = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0] using
        congrArg Units.val (hh (Units.mk0 x hx))
    rw [hz, one_mul]
  have hd := congrArg natDegree he
  rw [natDegree_X_pow, natDegree_X] at hd
  exact Int.natAbs_eq_zero.mp (by omega)

theorem separate [Infinite K] {a b : Lattice r} (h : a ≠ b) :
    ∃ t : TorusPoints K r, character a t ≠ character b t := by
  by_contra! h'
  apply h
  funext i
  apply sub_eq_zero.mp
  apply powers_separate (K := K)
  intro z
  have hz := h' (fun j => if i = j then z else 1)
  rw [character_coord, character_coord] at hz
  rw [zpow_sub, hz, mul_inv_cancel]

end Lattice
end
end CharTwo
