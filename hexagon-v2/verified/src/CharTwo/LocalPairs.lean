import CharTwo.LocalPages
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Paired coordinates for a square-zero linear part

The coordinates are u on the image, z on a complement to the image
in the kernel, and v on a complement to the kernel. The derivative
with respect to each u commutes with the linear differential.
-/

namespace CharTwo.Local.Pairs
noncomputable section
open MvPolynomial
variable {I J K : Type} [Field K]

abbrev Slots (I J : Type) := I ⊕ (J ⊕ I)

abbrev u (i : I) : Slots I J := Sum.inl i
abbrev z (j : J) : Slots I J := Sum.inr (Sum.inl j)
abbrev v (i : I) : Slots I J := Sum.inr (Sum.inr i)

theorem u_ne_v (i k : I) : u (J := J) i ≠ v k := by simp [u, v]
theorem u_ne_z (i : I) (j : J) : u i ≠ z j := by simp [u, z]
theorem z_ne_v (j : J) (i : I) : z j ≠ v i := by simp [z, v]

theorem u_inj : Function.Injective (u (I := I) (J := J)) := fun _ _ h => Sum.inl.inj h
theorem v_inj : Function.Injective (v (I := I) (J := J)) :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

local notation "A" => Q (Slots I J) K

/-- Exact form of the linear differential in these coordinates. -/
structure Paired (P : Split (Slots I J) K) : Prop where
  du : ∀ i, P.d₀ (X (u i)) = X (v i)
  dz : ∀ j, P.d₀ (X (z j)) = 0
  dv : ∀ i, P.d₀ (X (v i)) = 0

variable {P : Split (Slots I J) K} (h : Paired P)

open Classical in
/-- Set the chosen v coordinate to zero. -/
def reset (i : I) : Q (Slots I J) K →ₐ[K] Q (Slots I J) K :=
  aeval (fun s => if s = v i then 0 else X s)

theorem reset_v (i : I) : reset (J := J) (K := K) i (X (v i)) = 0 := by
  classical
  rw [reset, aeval_X, ite_eq_left rfl]

theorem reset_other (i : I) {s : Slots I J} (hs : s ≠ v i) :
    reset (K := K) i (X s) = X s := by
  classical
  rw [reset, aeval_X, ite_eq_right hs]

theorem reset_C (i : I) (c : K) : reset (J := J) i (C c) = C c := by
  rw [C_eq_algebraMap, AlgHom.commutes]

theorem reset_div (i : I) (f : A) : ∃ g, f = reset i f + X (v i) * g := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, by rw [reset_C, mul_zero, add_zero]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a+b, ?_⟩
    rw [map_add, mul_add, add_add_add_comm, ← ha, ← hb]
  | mul_X p j hp =>
    by_cases hj : j = v i
    · subst j
      exact ⟨p, by rw [map_mul, reset_v, mul_zero, zero_add, mul_comm]⟩
    · obtain ⟨g, hg⟩ := hp
      exact ⟨g * X j, by rw [map_mul, reset_other _ hj, ← mul_assoc, ← add_mul, ← hg]⟩

variable [CharP K 2]

theorem partial_sq (i : I) (f : A) : pderiv (u i) (pderiv (u i) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [C_eq_algebraMap, Derivation.map_algebraMap, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    have hj : pderiv (u i) (pderiv (u i) (X j : A)) = 0 := by
      by_cases he : j = u i
      · rw [he, pderiv_X_self, Derivation.map_one_eq_zero]
      · rw [pderiv_X_of_ne he, map_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.leibniz,
      Derivation.leibniz, hp, hj, smul_zero, smul_zero,
      zero_add, zero_add, smul_eq_mul, smul_eq_mul, mul_comm, twice K]

include h

omit [CharP K 2] in
theorem commutes (i : I) (f : A) :
    pderiv (u i) (P.d₀ f) = P.d₀ (pderiv (u i) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    have hj : pderiv (u i) (P.d₀ (X j)) = P.d₀ (pderiv (u i) (X j)) := by
      have he : P.d₀ (pderiv (u i) (X j)) = 0 := by
        by_cases e : j = u i
        · rw [e, pderiv_X_self, Derivation.map_one_eq_zero]
        · rw [pderiv_X_of_ne e, map_zero]
      rw [he]
      rcases j with j | j | j
      · rw [h.du, pderiv_X_of_ne (u_ne_v _ _).symm]
      · rw [h.dz, map_zero]
      · rw [h.dv, map_zero]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp, hj]
    ring

omit [CharP K 2] in
theorem reset_d (i : I) (f : A) :
    P.d₀ (reset i f) = reset i (P.d₀ f) + X (v i) * reset i (pderiv (u i) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [reset_C, C_eq_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero, mul_zero, zero_add]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add]
    exact add_add_add_comm _ _ _ _
  | mul_X p s hp =>
    have hs : P.d₀ (reset i (X s)) =
        reset i (P.d₀ (X s)) + X (v i) * reset i (pderiv (u i) (X s)) := by
      rcases s with j | j | j
      · change P.d₀ (reset i (X (u j))) = _ + _ * reset i (pderiv (u i) (X (u j)))
        rw [reset_other _ (u_ne_v _ _), h.du]
        by_cases he : j = i
        · rw [he, reset_v, pderiv_X_self, map_one, mul_one, zero_add]
        · rw [pderiv_X_of_ne (u_inj.ne he), map_zero, mul_zero, add_zero,
            reset_other _ (v_inj.ne he)]
      · change P.d₀ (reset i (X (z j))) = _ + _ * reset i (pderiv (u i) (X (z j)))
        rw [reset_other _ (z_ne_v _ _), h.dz, pderiv_X_of_ne (u_ne_z _ _).symm,
          map_zero, mul_zero, zero_add]
      · change P.d₀ (reset i (X (v j))) = _ + _ * reset i (pderiv (u i) (X (v j)))
        rw [h.dv, pderiv_X_of_ne (u_ne_v _ _).symm, map_zero, mul_zero, zero_add]
        by_cases he : j = i
        · rw [he, reset_v, map_zero]
        · rw [reset_other _ (v_inj.ne he), h.dv]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hs]
    ring

end
end CharTwo.Local.Pairs
