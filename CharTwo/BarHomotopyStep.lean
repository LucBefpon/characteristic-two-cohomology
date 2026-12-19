import CharTwo.BarEndomorphism

/-!
# Constructing an algebra-linear nullhomotopy

The contraction of the resolution is only field-linear. Coinduction
turns its composite with a chain map into an algebra-linear homotopy
step. For a chain map killing the trivial module, each step clears one
more input degree and leaves all previous degrees unchanged.
-/
namespace CharTwo.Bar.Resolution
noncomputable section

variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

/-- Extend the field-linear contraction by the coinduction adjunction. -/
def adjust (F : E ε) : E ε :=
  Coind.adjoint (((Coind.atOne K A (C ε)).comp (F.restrictScalars K)).comp (contract ε))

theorem adjust_apply (F : E ε) (x : I ε) (a : A) :
    adjust ε F x a = F (contract ε (a • x)) 1 := rfl

theorem adjust_zero (F : E ε) {x : I ε} (hx : x ∈ term ε 0) : adjust ε F x = 0 := by
  apply Coind.ext
  intro a
  rw [adjust_apply, contract_zero ε ((term ε 0).smul_mem a hx), map_zero]
  rfl

@[simp] theorem base_adjust (F : E ε) : base ε (adjust ε F) = 0 := by
  rw [base_apply, adjust_zero ε F (η_mem ε)]
  rfl

/-- Vanishing below an input degree, including inhomogeneous inputs. -/
def Below (F : E ε) (n : ℕ) : Prop :=
  ∀ m, m < n → ∀ x, AtMost ε x m → F x = 0

theorem adjust_vanish {n : ℕ} {F : E ε} (h : Below ε F n) {x : I ε} (hx : AtMost ε x n) :
    adjust ε F x = 0 := by
  cases n with
  | zero =>
    apply adjust_zero
    exact fun a l hl => hx a l (Nat.pos_of_ne_zero hl)
  | succ n =>
    apply Coind.ext
    intro a
    rw [adjust_apply, h n (Nat.lt_succ_self _) _ (contract_atMost ε (atMost_act ε hx a))]
    rfl

theorem contract_vanish {n : ℕ} {F : E ε} (h : Below ε F n) {x : I ε} (hx : AtMost ε x n) :
    F (contract ε x) = 0 := by
  cases n with
  | zero =>
    have hx0 : x ∈ term ε 0 := fun a l hl => hx a l (Nat.pos_of_ne_zero hl)
    rw [contract_zero ε hx0, map_zero]
  | succ n => exact h n (Nat.lt_succ_self _) _ (contract_atMost ε hx)

variable [Module.Finite K A]

theorem δ_atMost {n : ℕ} {x : I ε} (hx : AtMost ε x n) : AtMost ε (δ ε x) (n+1) := by
  intro a l hl
  rw [δ_apply, Cochain.add_apply, d_apply, (hx a).d l hl, zero_add]
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y _ =>
    rw [endValue_last]
    exact hx _ l (by simpa using hl)

/-- A step adds the coinduced correction to the accumulated homotopy. -/
def approx (F : E ε) : ℕ → E ε
  | 0 => 0
  | n+1 => approx F n + adjust ε (F - diff ε (approx F n))

def residual (F : E ε) (n : ℕ) : E ε := F - diff ε (approx ε F n)

theorem approx_succ (F : E ε) (n : ℕ) :
    approx ε F (n+1) = approx ε F n + adjust ε (residual ε F n) := rfl

theorem residual_succ (F : E ε) (n : ℕ) :
    residual ε F (n+1) = residual ε F n - diff ε (adjust ε (residual ε F n)) := by
  unfold residual
  rw [approx_succ, map_add, sub_sub]
  rfl

@[simp] theorem base_approx (F : E ε) (n : ℕ) : base ε (approx ε F n) = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih => rw [approx_succ, map_add, ih, base_adjust, add_zero]

@[simp] theorem base_residual (F : E ε) (n : ℕ) : base ε (residual ε F n) = base ε F := by
  rw [residual, map_sub, base_diff, base_approx, map_zero, sub_zero]

variable [CharP K 2]

@[simp] theorem diff_residual (F : E ε) (n : ℕ) : diff ε (residual ε F n) = diff ε F := by
  rw [residual, map_sub, diff_sq, sub_zero]

theorem adjust_boundary {n : ℕ} {F : E ε} (hc : diff ε F = 0) (hb : base ε F = 0)
    (h : Below ε F n) {x : I ε} (hx : AtMost ε x n) : diff ε (adjust ε F) x = F x := by
  rw [diff_apply, adjust_vanish ε h hx, map_zero, zero_add]
  apply Coind.ext
  intro a
  have hh := contraction ε (a • x)
  rw [adjust_apply, ← map_smul, eq_sub_of_add_eq hh, map_sub, map_sub,
    map_smul F a x, F.map_smul_of_tower, value_η ε F, hb, map_zero, smul_zero, sub_zero,
    ← (is_cycle ε F).mp hc, contract_vanish ε h (atMost_act ε hx a), map_zero,
    sub_zero, Coind.act_apply, one_mul]

theorem residual_vanish {F : E ε} (hc : diff ε F = 0) (hb : base ε F = 0) (n : ℕ) :
    Below ε (residual ε F n) n := by
  induction n with
  | zero => exact fun m hm => (Nat.not_lt_zero m hm).elim
  | succ n ih =>
    intro m hm x hx
    rw [residual_succ, LinearMap.sub_apply, adjust_boundary ε
      ((diff_residual ε F n).trans hc) ((base_residual ε F n).trans hb)
      ih (atMost_mono ε hx (Nat.le_of_lt_succ hm)), sub_self]

theorem approx_stable {F : E ε} (hc : diff ε F = 0) (hb : base ε F = 0)
    {x : I ε} {n m : ℕ} (hx : AtMost ε x n) (hn : n ≤ m) :
    approx ε F m x = approx ε F n x := by
  induction hn with
  | refl => rfl
  | @step m h ih =>
    rw [approx_succ, LinearMap.add_apply, adjust_vanish ε (residual_vanish ε hc hb _)
      (atMost_mono ε hx h), add_zero, ih]

end
end CharTwo.Bar.Resolution
