import PhaseTwo.ManuscriptLateTableaux

/-! # Proposition 12.1, coefficients at a lower bound for the order

The indicated coefficient may be zero. This convention permits
termwise addition at a common lower bound even in positive characteristic.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Polynomial
variable {n r m b : ℕ} {p q : Polynomial R} {a c : R}

def Initial (p : Polynomial R) (m : ℕ) (a : R) : Prop :=
  ∃ g, p = X^m * (C a + X*g)

namespace Initial

theorem zero (m : ℕ) : Initial (0 : Polynomial R) m 0 := ⟨0,by simp⟩

theorem pure (m : ℕ) (a : R) : Initial (X^m * C a) m a := ⟨0,by simp⟩

theorem constant (a : R) : Initial (C a) 0 a := by simpa using pure 0 a

theorem one : Initial (1 : Polynomial R) 0 1 := by simpa using constant (1 : R)

theorem power (m : ℕ) : Initial (X^m : Polynomial R) m 1 := by simpa using pure m (1 : R)

theorem add (h : Initial p m a) (h' : Initial q m c) : Initial (p+q) m (a+c) := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨f,rfl⟩ := h'
  exact ⟨g+f,by rw [map_add]; ring⟩

theorem mul (h : Initial p m a) (h' : Initial q b c) : Initial (p*q) (m+b) (a*c) := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨f,rfl⟩ := h'
  exact ⟨C a*f + C c*g + X*g*f,by rw [map_mul,pow_add]; ring⟩

theorem shift (h : Initial p m a) (q : Polynomial R) (hb : b < m) : Initial (p*q) b 0 := by
  obtain ⟨g,hg⟩ := h
  refine ⟨X^(m-(b+1)) * (C a + X*g)*q,?_⟩
  rw [hg,map_zero,zero_add]
  have he : X^m = (X^b * X * X^(m-(b+1)) : Polynomial R) := by
    rw [← pow_succ,← pow_add,Nat.add_sub_of_le hb]
  rw [he]
  ring

theorem lower (h : Initial p m a) (hb : b < m) : Initial p b 0 := by
  simpa using h.shift 1 hb

theorem larger (q : Polynomial R) (hb : b < m) : Initial (X^m * q) b 0 :=
  (power m).shift q hb

theorem sum {δ : Type} {s : Finset δ} {f : δ → Polynomial R} {u : δ → R}
    (h : ∀ i ∈ s, Initial (f i) m (u i)) :
    Initial (∑ i ∈ s, f i) m (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero _
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem selected {δ : Type} {s : Finset δ} {f : δ → Polynomial R} {i : δ} (hi : i ∈ s)
    (h : Initial (f i) m a) (h' : ∀ j ∈ s, j ≠ i → Initial (f j) m 0) :
    Initial (∑ j ∈ s, f j) m a := by
  classical
  have he : ∀ j ∈ s, Initial (f j) m (if j = i then a else 0) := by
    intro j hj
    by_cases hh : j = i
    · subst j; rw [ite_eq_left rfl]; exact h
    rw [ite_eq_right hh]; exact h' j hj hh
  simpa [hi] using sum he

theorem prod {δ : Type} {s : Finset δ} {f : δ → Polynomial R} {u : δ → R} {d : δ → ℕ}
    (h : ∀ i ∈ s, Initial (f i) (d i) (u i)) :
    Initial (∏ i ∈ s, f i) (∑ i ∈ s, d i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,prod_empty]; exact one
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem of_zero [IsDomain R] (h : Initial (0 : Polynomial R) m a) : a = 0 := by
  obtain ⟨g,hg⟩ := h
  have he := (mul_eq_zero.mp hg.symm).resolve_left (pow_ne_zero _ X_ne_zero)
  simpa using congrArg Polynomial.constantCoeff he

end Initial

end
end PhaseTwo.ManuscriptLate.Minors
