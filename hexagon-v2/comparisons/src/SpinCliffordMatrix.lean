import SpinCliffordWords
import Mathlib.Data.Matrix.Basis

/-!
# A faithful split hyperbolic Clifford matrix model

The row actions of the two elementary operators at a bit give the
Clifford relations. Products give all individual matrix units over the
base ring, including nonreduced rings.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

def gamma (R : Type) [CommRing R] (i : Fin n) (b : Bool) : Mat n R :=
  Matrix.of fun x y => if x i = b then if flip i x = y then 1 else 0 else 0

theorem gamma_mul (i : Fin n) (b : Bool) (M : Mat n R) (x y : Bits n) :
    (gamma R i b * M) x y = if x i = b then M (flip i x) y else 0 := by
  by_cases e : x i = b <;> simp [Matrix.mul_apply,gamma,e,ite_mul]

theorem gamma_map (f : R →+* S) (i : Fin n) (b : Bool) :
    (gamma R i b).map f = gamma S i b := by
  ext x y
  simp only [gamma,Matrix.map_apply,Matrix.of_apply]
  split_ifs <;> simp

theorem gamma_proj (i : Fin n) (b : Bool) (x y : Bits n) :
    (gamma R i b * gamma R i (!b)) x y =
      if x i = b then (1 : Mat n R) x y else 0 := by
  rw [gamma_mul]
  by_cases h : x i = b <;> simp [gamma,h,Matrix.one_apply]

def operators (n : ℕ) (R : Type) [CommRing R] : Pairs n (Mat n R) where
  op := gamma R
  nil i b := by
    ext x y
    rw [gamma_mul]
    by_cases h : x i = b <;> simp [gamma,h]
  cross i b := by
    ext x y
    have h₂ := gamma_proj (R := R) i (!b) x y
    rw [Bool.not_not] at h₂
    rw [Matrix.add_apply,gamma_proj,h₂]
    cases h : x i <;> cases b <;> simp
  distant i j hij b c := by
    apply Matrix.ext
    intro x y
    rw [gamma_mul,gamma_mul]
    simp only [gamma,Matrix.of_apply,flip_away hij,flip_away hij.symm,flip_comm hij]
    split_ifs <;> rfl

theorem Pairs.word_closed {A : Type} [Ring A] (a : Pairs n A) {P : A → Prop}
    (one : P 1) (gen : ∀ i b, P (a.op i b)) (mul : ∀ x y, P x → P y → P (x*y))
    (x y : Bits n) : P (a.word x y) := by
  induction n with
  | zero => exact one
  | succ n ih =>
    rw [word]
    apply mul
    · unfold cell
      split
      · exact mul _ _ (gen _ _) (gen _ _)
      exact gen _ _
    exact ih a.tail (fun i => gen i.succ) _ _

theorem word_off (x y : Bits n) (h : y ≠ x) (z : Bits n) :
    (operators n R).word x x y z = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
  have he := (operators n R).op_word i (x i) x
  rw [ite_eq_left rfl] at he
  have hy : (!(y i)) = x i := by
    cases a : y i <;> cases b : x i <;> simp_all
  have ht := congrArg (fun m : Mat n R => m (flip i y) z) he
  change (gamma R i (x i) * _) _ _ = (0:R) at ht
  rwa [gamma_mul,flip_here,hy,ite_eq_left rfl,flip_flip] at ht

theorem word_diag (x : Bits n) :
    (operators n R).word x x = Matrix.single x x 1 := by
  ext y z
  by_cases h : y = x
  · subst y
    have he := congrArg (fun m : Mat n R => m x z) (operators n R).word_sum
    simp only [Matrix.sum_apply] at he
    rw [Finset.sum_eq_single x (fun i _ hi => word_off i x hi.symm z)
      (by simp)] at he
    rw [he,Matrix.one_apply,Matrix.single_apply]
    simp
  rw [word_off x y h,Matrix.single_apply_of_row_ne (Ne.symm h)]

theorem gamma_single (i : Fin n) (x y : Bits n) :
    gamma R i (!(x i)) * Matrix.single x y 1 = Matrix.single (flip i x) y 1 := by
  ext z w
  rw [gamma_mul,Matrix.single_apply,Matrix.single_apply]
  have h : x = flip i z ↔ flip i x = z :=
    ⟨fun he => by rw [he,flip_flip],fun he => by rw [← he,flip_flip]⟩
  by_cases e : flip i x = z
  · subst z
    simp
  simp [h,e]

theorem word_step (i : Fin n) (x y : Bits n) :
    (operators n R).word (flip i x) y = gamma R i (!(x i)) * (operators n R).word x y := by
  let a := operators n R
  have he := a.op_word i (!(x i)) x
  rw [ite_eq_right (by cases x i <;> decide)] at he
  have h := congrArg (· * a.word x y) he
  rw [mul_assoc,a.word_mul,a.word_mul,ite_eq_left rfl,ite_eq_left rfl] at h
  exact h.symm

/-- Induction on the set of bits that may differ. -/
theorem bit_induction (y : Bits n) {P : Bits n → Prop} (hy : P y)
    (step : ∀ i x, P x → P (flip i x)) (x : Bits n) : P x := by
  suffices ∀ s : Finset (Fin n), ∀ v : Bits n, (∀ i, i ∉ s → v i = y i) → P v from
    this Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v h
    rw [funext (fun i => h i (Finset.notMem_empty _))]
    exact hy
  | @insert i s hi ih =>
    intro v h
    have hv (j : Fin n) (hj : j ∉ s) (hji : j ≠ i) : v j = y j := h j (by simp [hj,hji])
    by_cases e : v i = y i
    · exact ih v (fun j hj => by by_cases hji : j = i; rw [hji,e]; exact hv j hj hji)
    rw [← flip_flip i v]
    apply step
    apply ih
    intro j hj
    by_cases hji : j = i
    · rw [hji,flip_here]
      cases a : v i <;> cases b : y i <;> simp_all
    rw [flip_away hji,hv j hj hji]

theorem word_unit (x y : Bits n) :
    (operators n R).word x y = Matrix.single x y 1 := by
  apply bit_induction y (word_diag y) _ x
  intro i s hs
  rw [word_step,hs,gamma_single]

theorem generated (U : Subalgebra R (Mat n R)) (h : ∀ i b, gamma R i b ∈ U)
    (M : Mat n R) : M ∈ U := by
  rw [Matrix.matrix_eq_sum_single M]
  refine U.sum_mem fun x _ => U.sum_mem fun y _ => ?_
  have hm : (operators n R).word x y ∈ U :=
    (operators n R).word_closed U.one_mem h (fun _ _ => U.mul_mem) _ _
  have hn := U.smul_mem hm (M x y)
  rwa [word_unit,Matrix.smul_single,smul_eq_mul,mul_one] at hn

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
