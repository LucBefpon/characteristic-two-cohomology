import PhaseTwo.ManuscriptEarlyKoszulCycles

/-! # Truncated minimal resolutions in total multiplicity -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

/-- A differential at stage `n` has generators in total multiplicity `n`.
The columns form minimal homogeneous generators of the preceding kernel,
with the augmentation ideal at the first step. -/
inductive Stage (R : RingParts K A I) : ℕ → {X Y : Slots I} → Arrow R X Y → Prop
  | start : Stage R 0 (Arrow.zero R (origin I) (origin I))
  | step {n : ℕ} {X Y Z : Slots I} {g : Arrow R Y Z} {f : Arrow R X Y}
      (prev : Stage R n g) (pure : X.Pure (n+1))
      (cols : ∀ i, f.col i ∈ cycles g R.reg (X.deg i))
      (lift : ∀ a, (n : ℤ) < size a → ∀ y ∈ cycles g R.reg a,
        ∃ x ∈ rows R.reg X a, f.act A x = y)
      (minimal : ∀ a, size a = (n:ℤ)+1 → ∀ x ∈ cycles f R.reg a, x = 0) :
      Stage R (n+1) f

theorem Stage.pure (h : Stage R n f) : X.Pure n := by
  cases h with
  | start => intro i;exact map_zero size
  | step _ hp => exact hp

theorem Stage.small (h : Stage R n f) (hn : 0 < n) {x : X.idx → A}
    (hx : x ∈ cycles f R.reg a) (ha : size a ≤ n) : x = 0 := by
  cases h with
  | start => omega
  | @step m _ _ _ _ _ _ hp _ _ hm =>
    by_cases h₀ : size a < ↑(m+1 : ℕ)
    · exact rows_small hp (cycles_iff.mp hx).1 h₀
    exact hm a (by omega) x hx

/-- Existence of the next linear stage for any partial minimal resolution. -/
def Next (R : RingParts K A I) (n : ℕ) : Prop :=
  ∀ {X Y} (f : Arrow R X Y), Stage R n f → ∃ (Z : Slots I) (g : Arrow R Z X),
    Z.Pure (n+1) ∧ (∀ i, g.col i ∈ cycles f R.reg (Z.deg i)) ∧
    (∀ a, (n:ℤ) < size a → ∀ y ∈ cycles f R.reg a, ∃ x ∈ rows R.reg Z a, g.act A x = y) ∧
    (∀ a, size a = (n:ℤ)+1 → ∀ x ∈ cycles g R.reg a, x = 0)

end
end PhaseTwo.Manuscript.Koszul
