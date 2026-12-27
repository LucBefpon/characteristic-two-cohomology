import CharTwo.BarOrder
import CharTwo.BarDiagonal
import Mathlib.LinearAlgebra.Basis.Basic

/-! Coordinates of cochains in the dual word basis. A coefficient
assignment in one fixed length extends to a unique cochain of that
degree. -/

namespace CharTwo.Bar
noncomputable section
open MvPolynomial Cochain

variable {K V α ι : Type} [Field K] [NonUnitalRing V] [Module K V]

/-- Evaluate a cochain in a single variable slot. -/
def slot (f : Cochain K V) (l r : List V) : V →ₗ[K] K where
  toFun x := f (l ++ x :: r)
  map_add' := (f.multi l r).map_add
  map_smul' := (f.multi l r).map_smul

@[simp] theorem slot_apply (f : Cochain K V) (l r : List V) (x : V) :
    slot f l r x = f (l ++ x :: r) := rfl

/-- A linear functional, put in cohomological degree one. -/
def letter (L : V →ₗ[K] K) : Cochain K V :=
  ⟨fun l => match l with
    | [x] => L x
    | _ => 0, by
      constructor
      · intro l r
        cases l with
        | nil =>
          cases r with
          | nil => exact L.isLinear
          | cons => exact ⟨fun _ _ => (zero_add _).symm, fun _ _ => (smul_zero _).symm⟩
        | cons _ t =>
          cases t <;> exact ⟨fun _ _ => (zero_add _).symm, fun _ _ => (smul_zero _).symm⟩
      · refine ⟨1, ?_⟩
        intro l hl
        cases l with
        | nil => rfl
        | cons x l => cases l <;> first | rfl | simp at hl⟩

@[simp] theorem letter_nil (L : V →ₗ[K] K) : letter L [] = 0 := rfl

@[simp] theorem letter_single (L : V →ₗ[K] K) (x : V) : letter L [x] = L x := rfl

theorem letter_mem (L : V →ₗ[K] K) : letter L ∈ piece K V 1 := by
  intro l h
  cases l with
  | nil => rfl
  | cons x l => cases l <;> first | rfl | simp at h

@[simp] theorem letter_mul_cons (L : V →ₗ[K] K) (f : Cochain K V) (x : V) (l : List V) :
    (letter L * f) (x :: l) = L x * f l :=
  cup_append (letter_mem L) f [x] l rfl

theorem diagonal_letter [Fintype ι] (v : ι → V) (L : V →ₗ[K] K) :
    diagonal v (letter L) = ∑ i, X i * C (L (v i)) := by
  rw [diagonal_rec, letter_nil, map_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [of_mem_piece_zero (shift_mem (p := 0) (letter_mem L) (v i)), AlgHom.commutes,
    ← C_eq_algebraMap, shift_apply, letter_single]

variable (b : Module.Basis α K V)

theorem cochain_zero_of_basis (f : Cochain K V) (h : ∀ w : List α, f (w.map b) = 0) :
    f = 0 := by
  ext l
  induction l generalizing f with
  | nil => exact h []
  | cons x l ih =>
    have he : slot f [] l = 0 := by
      apply b.ext
      intro i
      exact ih (shift (b i) f) (fun w => h (i :: w))
    exact DFunLike.congr_fun he x

/-- Tensor of dual basis elements, in the indicated order. -/
def wordFunctional : List α → Cochain K V
  | [] => 1
  | i :: w => letter (b.coord i) * wordFunctional w

theorem wordFunctional_mem (w : List α) : wordFunctional b w ∈ piece K V w.length := by
  induction w with
  | nil => exact one_mem_piece
  | cons i w ih =>
    rw [wordFunctional, List.length_cons, add_comm]
    exact mul_mem_piece (letter_mem _) ih

theorem wordFunctional_eval [DecidableEq α] (a w : List α) :
    wordFunctional b a (w.map b) = if a = w then 1 else 0 := by
  induction a generalizing w with
  | nil => cases w <;> simp [wordFunctional]
  | cons i a ih =>
    cases w with
    | nil => simp [wordFunctional]
    | cons j w =>
      rw [wordFunctional, List.map_cons, letter_mul_cons, ih, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : j = i
      · subst j
        simp
      · simp [h, Ne.symm h]

/-- Extend coefficients indexed by basis words of length `n`.
Assignments at other lengths are ignored. -/
def realize [Fintype α] [DecidableEq α] (n : ℕ) (u : List α → K) : Cochain K V :=
  ∑ w ∈ (shortWords α n).filter (fun w => w.length = n), u w • wordFunctional b w

theorem realize_mem [Fintype α] [DecidableEq α] (n : ℕ) (u : List α → K) :
    realize b n u ∈ piece K V n := by
  apply Submodule.sum_mem
  intro w hw
  have he := (Finset.mem_filter.mp hw).2
  apply Submodule.smul_mem
  exact he ▸ wordFunctional_mem b w

theorem realize_eval [Fintype α] [DecidableEq α] (n : ℕ) (u : List α → K) (w : List α)
    (hw : w.length = n) : realize b n u (w.map b) = u w := by
  rw [realize, Bar.sum_apply, Finset.sum_eq_single_of_mem w (by simp [hw])]
  · simp [wordFunctional_eval]
  · intro a _ ha
    simp [wordFunctional_eval, ha]

theorem diagonal_zero_of_labels [Fintype ι] (v : ι → V) {f : Cochain K V} {p : ℕ}
    (hf : f ∈ piece K V p) (h : ∀ l : List ι, l.length = p → f (l.map v) = 0) :
    diagonal v f = 0 := by
  induction p generalizing f with
  | zero =>
    rw [of_mem_piece_zero hf, show f [] = 0 from h [] rfl, map_zero, map_zero]
  | succ p ih =>
    rw [diagonal_rec, mem_piece.mp hf [] (by simp), map_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ => by
      rw [ih (shift_mem hf (v i)) (fun l hl => h (i :: l) (by simp [hl])), mul_zero]

/-- Surjectivity before passing to cohomology, by lifting the linear
coordinates. -/
theorem diagonal_surjective_of_coords [Fintype ι] [DecidableEq ι] (v : ι → V) (L : ι → V →ₗ[K] K)
    (h : ∀ i j, L i (v j) = if i = j then 1 else 0) :
    Function.Surjective (diagonal (K := K) v) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨algebraMap K _ a, by rw [AlgHom.commutes, ← C_eq_algebraMap]⟩
  | add p q hp hq =>
    obtain ⟨f, rfl⟩ := hp
    obtain ⟨g, rfl⟩ := hq
    exact ⟨f + g, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨f, rfl⟩ := hp
    refine ⟨f * letter (L i), ?_⟩
    rw [map_mul, diagonal_letter]
    simp [h, apply_ite C, mul_ite]

end
end CharTwo.Bar
