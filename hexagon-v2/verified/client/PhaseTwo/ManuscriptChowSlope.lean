import PhaseTwo.ManuscriptChowLocalLengths

/-!
# Recovering the leading multiplicity from bounds with a fixed shift
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

open scoped ENat

def Slope (u : ℕ → ℕ∞) (a : ℤ) : Prop :=
  ∃ k b : ℕ, a = k ∧ ∀ n : ℕ, ∃ x : ℕ, u n = x ∧ x ≤ n*k+b ∧ n*k ≤ x+b

variable {u v t : ℕ → ℕ∞} {a b : ℤ}

theorem Slope.unique (h : Slope u a) (h' : Slope u b) : a = b := by
  obtain ⟨k,c,rfl,h⟩ := h
  obtain ⟨l,d,rfl,h'⟩ := h'
  let n := c+d+1
  obtain ⟨x,hx,h₁,h₂⟩ := h n
  obtain ⟨y,hy,h₃,h₄⟩ := h' n
  have hxy : x = y := by exact_mod_cast hx.symm.trans hy
  suffices k = l by rw [this]
  rcases lt_trichotomy k l with hl|hl|hl
  · have he := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ] at he
    omega
  · exact hl
  have he := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hl)
  rw [Nat.mul_succ] at he
  omega

theorem Slope.sum (h : Slope u a) (h' : Slope v b)
    (hi : ∀ n, t n ≤ u n + v n) (m : ℕ) (lo : ∀ n, u n + v n ≤ t (n+m)) :
    Slope t (a+b) := by
  obtain ⟨k,c,rfl,h⟩ := h
  obtain ⟨l,d,rfl,h'⟩ := h'
  refine ⟨k+l,c+d + m*(k+l),by simp,fun n => ?_⟩
  obtain ⟨x,hx,h₁,_⟩ := h n
  obtain ⟨y,hy,h₂,_⟩ := h' n
  have he := hi n
  rw [hx,hy,← Nat.cast_add] at he
  have ht : t n ≠ ⊤ := ne_of_lt (he.trans_lt (ENat.natCast_lt_top _))
  obtain ⟨z,hz⟩ := ENat.ne_top_iff_exists.mp ht
  rw [← hz] at he
  have hub : z ≤ x+y := by exact_mod_cast he
  refine ⟨z,hz.symm,by rw [Nat.mul_add];omega,?_⟩
  obtain ⟨w,hw,_,h₃⟩ := h (n-m)
  obtain ⟨r,hr,_,h₄⟩ := h' (n-m)
  by_cases hm : m ≤ n
  · have hl := lo (n-m)
    rw [Nat.sub_add_cancel hm,hw,hr,← Nat.cast_add,← hz] at hl
    have hl' : w+r ≤ z := by exact_mod_cast hl
    have hh : n * (k+l) = (n-m)*k+(n-m)*l + m*(k+l) := by
      rw [← Nat.mul_add,← Nat.add_mul,Nat.sub_add_cancel hm]
    omega
  have hh := Nat.mul_le_mul_right (k+l) (le_of_not_ge hm)
  omega

end
end PhaseTwo.ManuscriptChow
