import CharTwo.Bar
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Diagonal restriction of normalized bar cochains

For a family of vectors `v i` in the augmentation ideal, substitute the
generic element `∑ Xᵢ vᵢ` in every argument. The construction uses
polynomial coefficients, so it works over finite fields as well.
-/
namespace CharTwo.Bar
noncomputable section
open MvPolynomial Cochain

variable {K V ι : Type} [Field K] [NonUnitalRing V] [Module K V]
  [Fintype ι] (v : ι → V)

namespace Diagonal

/-- Sum of the substitutions in lengths up to `N`. -/
def trunc : ℕ → Cochain K V → MvPolynomial ι K
  | 0, f => C (f [])
  | n + 1, f => C (f []) + ∑ i, X i * trunc n (shift (v i) f)

@[simp] theorem trunc_zero (n : ℕ) : trunc v n (0 : Cochain K V) = 0 := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    have z : ∀ x : V, shift x (0 : Cochain K V) = 0 := fun _ => rfl
    simp [trunc, z, ih]

theorem trunc_add (n : ℕ) (f g : Cochain K V) :
    trunc v n (f + g) = trunc v n f + trunc v n g := by
  induction n generalizing f g with
  | zero => simp [trunc]
  | succ n ih =>
    have h : ∀ x, shift x (f + g) = shift x f + shift x g := fun _ => rfl
    simp only [trunc, h, ih, Cochain.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring

theorem trunc_smul (n : ℕ) (a : K) (f : Cochain K V) :
    trunc v n (a • f) = C a * trunc v n f := by
  induction n generalizing f with
  | zero => simp [trunc]
  | succ n ih =>
    have h : ∀ x, shift x (a • f) = a • shift x f := fun _ => rfl
    simp only [trunc, h, ih, Cochain.smul_apply, smul_eq_mul, map_mul, mul_add,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem trunc_mono {f : Cochain K V} {m n : ℕ} (hf : Raw.Bound f.val m) (h : m ≤ n) :
    trunc v m f = trunc v n f := by
  induction m generalizing n f with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      have hs : ∀ x, shift x f = 0 := fun x => Subtype.ext (hf.shift_zero x)
      simp [trunc, hs]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [trunc, trunc]
      exact congrArg (C (f []) + ·) <| Finset.sum_congr rfl fun i _ =>
        congrArg (X i * ·) (ih (f := shift (v i) f) (hf.shift _) (by omega))

def value (f : Cochain K V) : MvPolynomial ι K := trunc v f.bounded.choose f

theorem value_eq {f : Cochain K V} {n : ℕ} (hf : Raw.Bound f.val n) :
    value v f = trunc v n f := by
  unfold value
  rcases le_total f.bounded.choose n with h | h
  · exact trunc_mono _ f.bounded.choose_spec h
  · exact (trunc_mono _ hf h).symm

theorem value_add (f g : Cochain K V) : value v (f + g) = value v f + value v g := by
  obtain ⟨m, hm⟩ := f.bounded
  obtain ⟨n, hn⟩ := g.bounded
  rw [value_eq v (f := f + g) (hm.add hn), value_eq v (hm.mono (le_max_left m n)),
    value_eq v (hn.mono (le_max_right m n)), trunc_add]

theorem value_smul (a : K) (f : Cochain K V) :
    value v (a • f) = C a * value v f := by
  obtain ⟨n, hn⟩ := f.bounded
  rw [value_eq v (f := a • f) (hn.smul _), value_eq v hn, trunc_smul]

theorem value_rec (f : Cochain K V) :
    value v f = C (f []) + ∑ i, X i * value v (shift (v i) f) := by
  obtain ⟨n, hn⟩ := f.bounded
  have hs := hn.mono (Nat.le_succ n)
  rw [value_eq v hs, trunc]
  exact congrArg (C (f []) + ·) <| Finset.sum_congr rfl fun i _ =>
    congrArg (X i * ·) (value_eq v (f := shift (v i) f) (hs.shift _)).symm

theorem value_mul (f g : Cochain K V) : value v (f * g) = value v f * value v g := by
  obtain ⟨n, hn⟩ := f.bounded
  induction n generalizing f with
  | zero =>
    have he : f = f [] • 1 := by
      ext l
      cases l with
      | nil => simp
      | cons x l => rw [hn (x :: l) (by simp)]; simp
    calc
      value v (f * g) = value v ((f [] • 1) * g) := by rw [← he]
      _ = value v f * value v g := by
        rw [smul_mul_assoc, one_mul, value_smul, value_eq v hn, trunc]
  | succ n ih =>
    have h : ∀ x, shift x (f * g) = f [] • shift x g + shift x f * g :=
      fun x => Subtype.ext (Raw.shift_cup x f.val g.val)
    rw [value_rec v (f * g), value_rec v f, mul_nil, map_mul]
    simp only [h, value_add, value_smul, ih (f := shift _ f) (hn.shift _),
      mul_add, Finset.sum_add_distrib]
    rw [add_mul, Finset.sum_mul]
    have hg : C (f []) * value v g =
        C (f []) * C (g []) + ∑ i, X i * (C (f []) * value v (shift (v i) g)) := by
      rw [value_rec v g, mul_add, Finset.mul_sum]
      exact congrArg (C (f []) * C (g []) + ·) <| Finset.sum_congr rfl fun _ _ =>
        mul_left_comm _ _ _
    rw [hg, add_assoc]
    simp only [mul_assoc]

end Diagonal

/-- Restriction to the generic diagonal, with the polynomial cup product. -/
def diagonal : Cochain K V →ₐ[K] MvPolynomial ι K where
  toFun := Diagonal.value v
  map_zero' := (Diagonal.value_eq v (f := 0) (Raw.bound_zero 0)).trans
    (Diagonal.trunc_zero v 0)
  map_one' := by
    rw [Diagonal.value_eq v (f := 1) Raw.bound_unit]
    simp [Diagonal.trunc]
  map_add' := Diagonal.value_add v
  map_mul' := Diagonal.value_mul v
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Diagonal.value_smul,
      Diagonal.value_eq v (f := 1) Raw.bound_unit]
    simp [Diagonal.trunc]

theorem diagonal_rec (f : Cochain K V) :
    diagonal v f = C (f []) + ∑ i, X i * diagonal v (shift (v i) f) :=
  Diagonal.value_rec v f

theorem diagonal_homogeneous {f : Cochain K V} {p : ℕ} (hf : f ∈ piece K V p) :
    (diagonal v f).IsHomogeneous p := by
  induction p generalizing f with
  | zero =>
    rw [of_mem_piece_zero hf, AlgHom.commutes, ← C_eq_algebraMap]
    exact isHomogeneous_C _ _
  | succ p ih =>
    rw [diagonal_rec, mem_piece.mp hf [] (by simp), map_zero, zero_add, add_comm p 1]
    exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).mul (ih (shift_mem hf _))

theorem diagonal_part (n : ℕ) (f : Cochain K V) :
    diagonal v (part K V n f) = homogeneousComponent n (diagonal v f) := by
  obtain ⟨N, hN⟩ := sum_parts f
  rw [← hN, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
    (diagonal_homogeneous v (part_mem i f)))]
  by_cases h : n = i
  · subst n
    rw [part_same (part_mem i f), ite_eq_left rfl]
  · rw [part_other (part_mem i f) h, map_zero]
    simp [h]

/-- At an ordinary point, the polynomial is the value of the
multilinear form at the repeated vector. -/
theorem eval_diagonal {p : ℕ} {f : Cochain K V} (hf : f ∈ piece K V p) (a : ι → K) :
    eval a (diagonal v f) = f (List.replicate p (∑ i, a i • v i)) := by
  induction p generalizing f with
  | zero =>
    rw [of_mem_piece_zero hf, AlgHom.commutes, ← C_eq_algebraMap, eval_C,
      List.replicate_zero, Cochain.algebraMap_apply, Raw.unit_nil, mul_one]
  | succ p ih =>
    let r := List.replicate p (∑ i, a i • v i)
    let L : V →ₗ[K] K := {
      toFun x := f (x :: r)
      map_add' := (f.multi [] r).map_add
      map_smul' := (f.multi [] r).map_smul }
    rw [diagonal_rec, mem_piece.mp hf [] (by simp), map_zero, zero_add, map_sum,
      List.replicate_succ]
    change _ = L (∑ i, a i • v i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, eval_X, ih (shift_mem hf _), map_smul]
    rfl

/-- Substitution of the first slot and then the diagonal in all
remaining slots is linear in that first vector. -/
def firstDiagonal (f : Cochain K V) : V →ₗ[K] MvPolynomial ι K where
  toFun x := diagonal v (shift x f)
  map_add' x y := by rw [shift_add, map_add]
  map_smul' a x := by rw [shift_smul, map_smul]; rfl

end
end CharTwo.Bar
