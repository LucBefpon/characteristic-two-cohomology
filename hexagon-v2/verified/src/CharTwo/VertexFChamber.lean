import CharTwo.VertexFIterates

/-!
# Separation of finitely many weights by Frobenius powers

A cofinal positive weight δ permits clearing any homogeneous denominator.
An iterated selection i ↦ δ + 2i separates distinct weights on a finite
support as soon as the exponent is large enough. No choice of fundamental
weights in the character lattice is needed.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

set_option autoImplicit false

variable {ι : Type} [AddCommMonoid ι] {δ : ι}

def key (δ i : ι) : ι := δ + (i+i)

structure Chamber (δ : ι) : Prop where
  separates : ∀ i j : ι, i ≠ j → ∃ a : ι →+ ℤ, a i ≠ a j
  cofinal : ∀ i : ι, ∃ (n : ℕ) (j : ι), i+j = n • δ

namespace Chamber

variable (C : Chamber δ)

include C in
theorem injective : Function.Injective (key δ) := by
  intro i j h
  by_contra hn
  obtain ⟨a,ha⟩ := C.separates _ _ hn
  have he := congrArg a h
  simp only [key,map_add] at he
  omega

theorem offset (a : ι →+ ℤ) (n : ℕ) (i j : ι) :
    a ((key δ)^[n] i) - a ((key δ)^[n] j) = (2:ℤ)^n * (a i - a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc,← ih]
    simp only [key,map_add]
    omega

include C in
theorem separate (i j : ι) : ∃ b : ℕ, ∀ n ≥ b, ∀ x y z : ι,
    i+z = (key δ)^[n] x → j+z = (key δ)^[n] y → i = j := by
  by_cases h : i = j
  · exact ⟨0,fun _ _ _ _ _ _ _ => h⟩
  obtain ⟨a,ha⟩ := C.separates _ _ h
  refine ⟨(a i-a j).natAbs,fun n hn x y z hx hy => ?_⟩
  have he := offset (δ := δ) a n x y
  rw [← hx,← hy,map_add,map_add,add_sub_add_right_eq_sub] at he
  have hd : 2^n ∣ (a i - a j).natAbs := by
    rw [he,Int.natAbs_mul,Int.natAbs_pow]
    exact dvd_mul_right _ _
  have hp : 0 < (a i-a j).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr ha)
  exact False.elim ((Nat.lt_two_pow_self (n := n)).not_ge ((Nat.le_of_dvd hp hd).trans hn))

include C in
theorem finite_separation (i : ι) (S : Finset ι) : ∃ b : ℕ, ∀ n ≥ b, ∀ j ∈ S,
    ∀ x y z : ι, i+z = (key δ)^[n] x → j+z = (key δ)^[n] y → i = j := by
  choose b hb using C.separate i
  exact ⟨S.sup b,fun n hn j hj => hb j n ((Finset.le_sup (f := b) hj).trans hn)⟩

include C in
theorem clear (i : ι) (n : ℕ) :
    ∃ (m : ℕ) (j : ι), i+j = (key δ)^[n] (m • δ) := by
  induction n with
  | zero => exact C.cofinal i
  | succ n ih =>
    obtain ⟨m,j,hj⟩ := ih
    refine ⟨m,j+(δ+(i+j)),?_⟩
    rw [Function.iterate_succ_apply',key,← hj]
    ac_rfl

end Chamber
end CharTwo.Vertex.FRegular
